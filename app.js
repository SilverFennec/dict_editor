/* ============================================================================
 * Saraiki Dictionary: viewer and editor
 *
 * Loads the dictionary from a JSON file, lets you search and browse it, and,
 * in edit mode, lets you correct, add and delete entries right on the page.
 * Edits stay in memory, are kept as a draft in this browser, and are written
 * out with "Download JSON".
 *
 * Contents
 *   1. Settings
 *   2. Page elements and app state
 *   3. Text helpers
 *   4. Dictionary model      entries -> headword groups -> search results
 *   5. Rendering             what appears on screen
 *   6. Editing               changes, undo and redo, drafts, download
 *   7. Editing in place      text boxes, Add and Delete buttons
 *   8. Toast messages
 *   9. Loading and start-up
 *
 * Vocabulary
 *   entry     one record in the JSON file: { page, saraiki, roman, pos, definition, related }
 *   headword  an entry whose `related` flag is false
 *   group     a headword plus the related entries after it; one card on screen
 * ========================================================================= */

(function () {
  'use strict';


  /* ==========================================================================
   * 1. Settings
   * ======================================================================= */

  const DATA_URL = 'saraiki_dictionary.json';   // the dictionary file, next to this page
  const GROUPS_PER_PAGE = 30;
  const RELATED_OPEN_LIMIT = 5;                        // groups with this many related entries or fewer start expanded
  const TOAST_DURATION_MS = 8000;
  const DRAFT_STORAGE_KEY = 'saraiki-dictionary-draft';

  // An entry's fields, in the order they are written to the JSON file.
  const ENTRY_FIELDS = ['page', 'saraiki', 'roman', 'pos', 'definition', 'related'];


  /* ==========================================================================
   * 2. Page elements and app state
   * ======================================================================= */

  const byId = id => document.getElementById(id);

  const dom = {
    editToggle: byId('edit-toggle'),
    editBar: byId('edit-bar'),
    undoButton: byId('undo'),
    redoButton: byId('redo'),
    downloadButton: byId('download'),
    discardButton: byId('discard'),
    editStatus: byId('edit-status'),

    search: byId('search'),
    searchOptions: byId('search-options'),
    optionsSummary: byId('options-summary'),
    inHeadword: byId('opt-headword'),
    inDefinition: byId('opt-definition'),
    letterRow: byId('letter-row'),
    resultCount: byId('result-count'),
    entryList: byId('entry-list'),
    prevPage: byId('prev-page'),
    nextPage: byId('next-page'),
    pageNumber: byId('page-number'),
    pageCount: byId('page-count'),

    posOptions: byId('pos-options'),
    toastRegion: byId('toast-region'),
  };

  const state = {
    fileName: DATA_URL.split('/').pop(),

    entries: [],          // every entry in dictionary order; changed only through the functions in section 6
    groups: [],           // derived from entries by rebuildGroups()
    groupOfEntry: [],     // entry index -> the group it belongs to
    letters: [],          // buttons for the jump-to-letter row

    options: { inHeadword: true, inDefinition: true, match: 'contains' },   // the Search options panel
    searchTerms: [],      // normalised words typed in the search box
    results: [],          // the groups being listed: every group, or the search hits
    shownGroups: [],      // the groups on the current page
    page: 0,              // zero-based

    editMode: false,
    undoStack: [],        // changes made, oldest first
    redoStack: [],        // changes undone, most recently undone last
    downloadedChange: null,   // the latest change at the time of the last download
    fingerprint: '',          // identifies the loaded data, so a draft is only restored onto the same data
    draftSaved: false,        // whether the latest edits made it into browser storage
  };


  /* ==========================================================================
   * 3. Text helpers
   * ======================================================================= */

  /**
   * Lower-cases text and strips accents, vowel marks and spelling variants, so a
   * search matches however the word was typed.
   */
  function normalize(text) {
    return (text || '')
      .replace(/<\/?u>/g, '')
      .normalize('NFD')
      .replace(/[\u0300-\u036f\u064b-\u065f\u0670\u200c]/g, '')   // accents, Arabic vowel marks, zero-width non-joiner
      .replace(/[\u064a\u0649]/g, '\u06cc')                       // Arabic yeh and alef maksura -> Farsi yeh
      .replace(/\u0643/g, '\u06a9')                                // Arabic kaf -> Farsi kaf
      .toLowerCase();
  }

  const HTML_ESCAPES = { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' };

  function escapeHtml(value) {
    return String(value ?? '').replace(/[&<>"']/g, character => HTML_ESCAPES[character]);
  }

  /** Roman spellings may contain <u>...</u> to underline letters. Everything else is escaped. */
  function romanToHtml(text) {
    return escapeHtml(text).replace(/&lt;(\/?)u&gt;/g, '<$1u>');
  }

  /** How an entry is named in messages: \u201cAbási\u201d, or "a blank entry" if it has no headword yet. */
  function describe(entry) {
    const name = (entry.roman || entry.saraiki || '').replace(/<\/?u>/g, '');
    return name ? `\u201c${name}\u201d` : 'a blank entry';
  }

  /** Trims text and turns every run of spaces, tabs and line breaks into one space. */
  const tidy = text => text.replace(/\s+/g, ' ').trim();

  const formatNumber = number => number.toLocaleString();

  const plural = (count, singular, pluralForm) => `${count} ${count === 1 ? singular : pluralForm}`;


  /* ==========================================================================
   * 4. Dictionary model
   * ======================================================================= */

  // Normalised text is worked out once per entry. Entries are never modified (an edit
  // replaces the entry with a new object), so a cached value can never go stale.
  const searchTextCache = new WeakMap();

  function searchTextOf(entry) {
    let text = searchTextCache.get(entry);
    if (!text) {
      text = {
        saraiki: tidy(normalize(entry.saraiki)),
        roman: tidy(normalize(entry.roman)),
        definition: tidy(normalize(entry.definition)),
      };
      searchTextCache.set(entry, text);
    }
    return text;
  }

  /** An entry needs a headword (Saraiki or roman) and a definition. */
  const isIncomplete = entry => !entry.definition || (!entry.saraiki && !entry.roman);

  const countIncompleteEntries = () => state.entries.reduce((count, entry) => count + (isIncomplete(entry) ? 1 : 0), 0);

  /**
   * Splits the flat entry list into groups. A related entry belongs to the closest
   * headword above it; the first entry always starts a group.
   *
   * A group covers entries[start .. end-1]. `head` is the headword's entry object.
   */
  function buildGroups(entries) {
    const groups = [];
    const groupOfEntry = [];

    entries.forEach((entry, index) => {
      let group = groups[groups.length - 1];
      if (!entry.related || !group) {
        group = { start: index, end: index, head: entry };
        groups.push(group);
      }
      group.end = index + 1;
      groupOfEntry.push(group);
    });

    groups.forEach(group => addSearchText(group, entries));
    return { groups, groupOfEntry };
  }

  /** Adds (or refreshes) the text a search looks through on a group. */
  function addSearchText(group, entries) {
    const members = entries.slice(group.start, group.end);
    const head = searchTextOf(group.head);

    group.headSaraiki = head.saraiki;
    group.headRoman = head.roman;
    group.relatedHeadwords = members.slice(1).map(headwordText).join('|');
    group.allText = members.map(entry => `${headwordText(entry)} ${searchTextOf(entry).definition}`).join('|');

    // Used by the Search options: headword spellings (compared whole) and definitions, kept apart.
    group.mainHeads = spellingsOf(group.head);
    group.relatedHeads = members.slice(1).flatMap(spellingsOf);
    group.headText = members.map(headwordText).join('|');
    group.defText = members.map(entry => searchTextOf(entry).definition).join('|');
  }

  /** An entry's Saraiki and roman spellings (the ones it has), normalised. */
  function spellingsOf(entry) {
    const text = searchTextOf(entry);
    return [text.saraiki, text.roman].filter(Boolean);
  }

  function headwordText(entry) {
    const text = searchTextOf(entry);
    return `${text.saraiki} ${text.roman}`;
  }

  /**
   * Finds the groups that match what was typed, best matches first, following the
   * Search options (where to look, how to match). With no search words, every group
   * is returned in dictionary order.
   */
  function searchGroups(groups, terms, options) {
    if (!terms.length) return groups;

    const rankOf = makeMatcher(terms, options);
    const hits = [];
    for (const group of groups) {
      const rank = rankOf(group);
      if (rank >= 0) hits.push({ group, rank });
    }
    hits.sort((a, b) => b.rank - a.rank);   // equal ranks keep dictionary order
    return hits.map(hit => hit.group);
  }

  /**
   * Returns a function giving a group's rank (higher is better), or -1 if it does not match.
   * It also sets group.relatedHit when a related entry's headword matched, so that list opens.
   *
   *   Contains            every word typed appears somewhere, in any order
   *   Begins / Ends / Exact   the typed text is matched as one phrase. A headword must begin with it,
   *                       end with it, or be exactly it. In definitions it must begin, end, or be
   *                       whole words (so "come" does not match "become").
   */
  function makeMatcher(terms, { inHeadword, inDefinition, match }) {
    if (match === 'contains') {
      const field = inHeadword && inDefinition ? 'allText' : inHeadword ? 'headText' : 'defText';
      return group => {
        group.relatedHit = inHeadword && terms.some(term => group.relatedHeadwords.includes(term));
        if (!terms.every(term => group[field].includes(term))) return -1;
        return inHeadword ? rankMatch(group, terms[0]) : 0;
      };
    }

    const phrase = terms.join(' ');
    const headTest = {
      begins: spelling => spelling.startsWith(phrase),
      ends: spelling => spelling.endsWith(phrase),
      exact: spelling => spelling === phrase,
    }[match];

    const word = '\\p{L}\\p{N}\\p{M}';   // what counts as part of a word
    const escaped = phrase.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
    const definitionTest = new RegExp(
      (match === 'ends' ? '' : `(?:^|[^${word}])`) + escaped + (match === 'begins' ? '' : `(?![${word}])`),
      'u');

    return group => {
      group.relatedHit = inHeadword && group.relatedHeads.some(headTest);
      if (inHeadword && group.mainHeads.some(headTest)) return 3;
      if (group.relatedHit) return 1;
      return inDefinition && definitionTest.test(group.defText) ? 0 : -1;
    };
  }

  function rankMatch(group, term) {
    if (group.headSaraiki.startsWith(term) || group.headRoman.startsWith(term)) return 3;   // headword starts with it
    if (group.headSaraiki.includes(term) || group.headRoman.includes(term)) return 2;       // headword contains it
    if (group.relatedHeadwords.includes(term)) return 1;                                    // a related headword contains it
    return 0;                                                                               // only definitions match
  }

  /**
   * The jump-to-letter row: one button for each alphabet entry, in dictionary order. An alphabet
   * entry is a headword that is a single letter and whose definition mentions "letter", such as
   * "ب Be: The second letter of the W. P. Alphabet". Each button jumps to its own entry.
   */
  function findLetters(groups) {
    const singleLetter = /^[\u0600-\u06ff\u0750-\u077f]$/;
    const letters = [];

    groups.forEach((group, groupIndex) => {
      const isAlphabetEntry = singleLetter.test(group.headSaraiki)
        && searchTextOf(group.head).definition.includes('letter');
      if (isAlphabetEntry) letters.push({ letter: group.head.saraiki.trim(), firstGroup: groupIndex });
    });

    return letters;
  }

  function rebuildGroups() {
    const { groups, groupOfEntry } = buildGroups(state.entries);
    state.groups = groups;
    state.groupOfEntry = groupOfEntry;
    state.letters = findLetters(groups);
  }

  /** Re-runs the search box against the current groups. */
  function runSearch({ resetPage }) {
    state.searchTerms = normalize(dom.search.value).split(/\s+/).filter(Boolean);
    state.results = searchGroups(state.groups, state.searchTerms, state.options);
    if (resetPage) state.page = 0;
  }

  const optionsAreDefault = () =>
    state.options.inHeadword && state.options.inDefinition && state.options.match === 'contains';

  /**
   * Reads the Search options boxes into state.options, and shows a short summary beside the
   * panel heading while they differ from the default. One of Headword / Definition always stays ticked.
   */
  function readSearchOptions(changed = dom.inHeadword) {
    if (!dom.inHeadword.checked && !dom.inDefinition.checked) changed.checked = true;

    const match = dom.searchOptions.querySelector('input[name="match"]:checked');
    state.options = { inHeadword: dom.inHeadword.checked, inDefinition: dom.inDefinition.checked, match: match.value };

    const parts = [];
    if (!state.options.inHeadword) parts.push('Definition only');
    if (!state.options.inDefinition) parts.push('Headword only');
    if (state.options.match !== 'contains') parts.push(match.closest('label').textContent.trim());
    dom.optionsSummary.textContent = parts.join(' \u00b7 ');
  }


  /* ==========================================================================
   * 5. Rendering
   * ======================================================================= */

  /** Saraiki spelling, roman spelling and part of speech, as plain text. */
  function headingHtml(entry) {
    const saraiki = entry.saraiki
      ? `<span class="saraiki" lang="skr" dir="rtl">${escapeHtml(entry.saraiki)}</span>`
      : '';
    const roman = entry.roman ? `<span class="roman">${romanToHtml(entry.roman)}</span>` : '';
    const pos = entry.pos ? `<span class="pos">${escapeHtml(entry.pos)}</span>` : '';
    return saraiki + roman + pos;
  }

  /** One entry as plain text (reading mode). Only headwords show their page here. */
  function entryTextHtml(entry, { showPage }) {
    return `
      <div class="entry-head">
        ${headingHtml(entry)}
        ${showPage ? `<span class="page-ref">p. ${escapeHtml(entry.page)}</span>` : ''}
      </div>
      <p class="definition">${escapeHtml(entry.definition)}</p>`;
  }

  /**
   * One entry as text boxes and buttons (edit mode). Each box saves itself when you
   * leave it (see section 7), so there is nothing to open and no Save button.
   */
  function entryEditorHtml(index, group) {
    const entry = state.entries[index];
    const isHeadword = index === group.start;
    const names = `field-roman-${index} field-saraiki-${index}`;   // the entry's name, read live by screen readers

    const textBox = (name, label, attributes = '') => `
      <input class="field field-${name}" id="field-${name}-${index}" data-field="${name}" data-index="${index}"
             value="${escapeHtml(entry[name])}" placeholder="${label}" aria-label="${label}"
             autocomplete="off" spellcheck="false" ${attributes}>`;

    const button = (action, label, extraClass = '') => `
      <button type="button" class="small ${extraClass}" id="${action}-${index}" data-action="${action}" data-index="${index}"
              aria-labelledby="${action}-${index} ${names}">${label}</button>`;

    return `
      <div class="entry-head">
        ${textBox('saraiki', 'Saraiki', 'lang="skr" dir="rtl"')}
        ${textBox('roman', 'Roman')}
        ${textBox('pos', 'Part of speech', 'list="pos-options" autocapitalize="off"')}
      </div>
      <textarea class="field field-definition" id="field-definition-${index}" data-field="definition" data-index="${index}"
                rows="1" placeholder="Definition" aria-label="Definition">${escapeHtml(entry.definition)}</textarea>
      <div class="entry-actions">
        <span class="entry-meta">
          <label class="page-field">Page
            <input class="field field-page" data-field="page" data-index="${index}" value="${escapeHtml(entry.page)}"
                   inputmode="numeric" pattern="[0-9]*" size="4" autocomplete="off"></label>
          <label class="related-flag">
            <input type="checkbox" data-field="related" data-index="${index}"${entry.related ? ' checked' : ''}> Related entry</label>
        </span>
        <span class="entry-buttons">
          ${isHeadword ? button('add-related', 'Add related') + button('add-below', 'Add below') : ''}
          ${button('delete', 'Delete', 'danger')}
        </span>
      </div>
      <p class="entry-note"${isIncomplete(entry) ? '' : ' hidden'}>Add a headword and a definition to finish this entry.</p>`;
  }

  /** In edit mode an entry's box is flagged if unfinished, and named after its headword. */
  const unfinishedClass = index => (state.editMode && isIncomplete(state.entries[index]) ? ' is-incomplete' : '');
  const nameAttribute = index => (state.editMode ? ` aria-labelledby="field-roman-${index} field-saraiki-${index}"` : '');

  /** A group starts expanded if it has few related entries, or if the search matched one of them. */
  function startsOpen(group) {
    const relatedCount = group.end - group.start - 1;
    return relatedCount <= RELATED_OPEN_LIMIT
      || (state.searchTerms.length > 0 && Boolean(group.relatedHit));
  }

  function relatedHtml(group, openStates) {
    const open = openStates.get(group.head) ?? startsOpen(group);
    const relatedEntries = state.entries.slice(group.start + 1, group.end);

    const items = relatedEntries.map((entry, i) => {
      const index = group.start + 1 + i;
      const body = state.editMode ? entryEditorHtml(index, group) : entryTextHtml(entry, { showPage: false });
      const role = state.editMode ? ' role="group"' : '';
      return `
        <div class="related-entry${unfinishedClass(index)}" data-index="${index}" tabindex="-1"${role}${nameAttribute(index)}>
          ${body}
        </div>`;
    }).join('');

    const summary = plural(relatedEntries.length, 'related entry', 'related entries');
    return `<details class="related"${open ? ' open' : ''}><summary>${summary}</summary>${items}</details>`;
  }

  function groupHtml(group, openStates) {
    const hasRelated = group.end - group.start > 1;
    const body = state.editMode
      ? entryEditorHtml(group.start, group)
      : entryTextHtml(group.head, { showPage: true });

    return `
      <article class="entry${unfinishedClass(group.start)}" data-index="${group.start}" tabindex="-1"${nameAttribute(group.start)}>
        ${body}
        ${hasRelated ? relatedHtml(group, openStates) : ''}
      </article>`;
  }

  function noMatchesHtml() {
    const hint = state.editMode && state.searchTerms.length
      ? ' To add this word, search for a nearby headword and choose Add below.'
      : '';
    const loosen = optionsAreDefault() ? '' : ' Or loosen the search options.';
    return `<p class="message">No matches. Try fewer letters or a different spelling.${loosen}${hint}</p>`;
  }

  /**
   * Draws the current page of results.
   * `openStates` says which "related entries" lists were open (see readOpenStates);
   * groups not in it fall back to their default.
   */
  function renderPage(openStates = new Map()) {
    const pageCount = Math.max(1, Math.ceil(state.results.length / GROUPS_PER_PAGE));
    state.page = Math.min(Math.max(state.page, 0), pageCount - 1);

    const first = state.page * GROUPS_PER_PAGE;
    state.shownGroups = state.results.slice(first, first + GROUPS_PER_PAGE);

    dom.entryList.innerHTML = state.shownGroups.length
      ? state.shownGroups.map(group => groupHtml(group, openStates)).join('')
      : noMatchesHtml();
    fitTextareas();

    const listed = state.searchTerms.length ? 'matches' : 'headwords';
    dom.resultCount.textContent = state.shownGroups.length
      ? `${formatNumber(first + 1)}\u2013${formatNumber(first + state.shownGroups.length)} of ${formatNumber(state.results.length)} ${listed}`
      : '0 matches';

    dom.pageNumber.value = state.page + 1;
    dom.pageNumber.max = pageCount;
    dom.pageCount.textContent = `of ${formatNumber(pageCount)}`;
    dom.prevPage.disabled = state.page === 0;
    dom.nextPage.disabled = state.page >= pageCount - 1;
  }

  function renderLetterRow() {
    dom.letterRow.innerHTML = state.letters
      .map(({ letter, firstGroup }) => `<button type="button" lang="skr" data-group="${firstGroup}">${escapeHtml(letter)}</button>`)
      .join('');
  }

  function renderEditBar() {
    const edits = state.undoStack.length;
    const unfinished = countIncompleteEntries();

    dom.undoButton.disabled = edits === 0;
    dom.redoButton.disabled = state.redoStack.length === 0;
    dom.downloadButton.disabled = unfinished > 0;
    dom.discardButton.disabled = edits === 0;

    const sentences = [
      edits === 0
        ? 'No edits yet. Click or tap any text to change it.'
        : `${plural(edits, 'edit', 'edits')}, ${hasUndownloadedEdits() ? 'not downloaded yet' : 'downloaded'}.`,
    ];
    if (unfinished) {
      sentences.push(`${plural(unfinished, 'entry needs', 'entries need')} a headword and a definition before you can download.`);
    }
    dom.editStatus.textContent = sentences.join(' ');
  }

  /** The suggestions offered in the "Part of speech" boxes: every value already in the dictionary. */
  function fillPartOfSpeechOptions() {
    const values = [...new Set(state.entries.map(entry => entry.pos).filter(Boolean))].sort();
    dom.posOptions.innerHTML = values.map(value => `<option value="${escapeHtml(value)}"></option>`).join('');
  }

  /**
   * Makes definition boxes exactly as tall as their text, so nothing is hidden or scrolls.
   * Pass one box, or an element containing boxes; by default every box on the page.
   */
  function fitTextareas(root = dom.entryList) {
    const boxes = root.matches('textarea') ? [root] : [...root.querySelectorAll('textarea')];
    boxes.forEach(box => { box.style.height = 'auto'; });                     // let each shrink to one row...
    const heights = boxes.map(box => box.scrollHeight + box.offsetHeight - box.clientHeight);   // ...measure its text (plus border)...
    boxes.forEach((box, i) => { if (heights[i] > 0) box.style.height = `${heights[i]}px`; });  // ...then set that height
  }

  // Widths change when the window resizes or web fonts arrive, and that changes how text wraps.
  let fitQueued = false;
  function queueFit() {
    if (fitQueued) return;
    fitQueued = true;
    requestAnimationFrame(() => {
      fitQueued = false;
      fitTextareas();
    });
  }

  /** Remembers which "related entries" lists are open, so a redraw leaves them as they are. */
  function readOpenStates() {
    const openStates = new Map();
    state.shownGroups.forEach((group, i) => {
      const details = dom.entryList.children[i]?.querySelector('details');
      if (details) openStates.set(group.head, details.open);
    });
    return openStates;
  }

  /** The element holding one entry on the current page (a card, or a related entry inside one). */
  const entryElement = index => dom.entryList.querySelector(`:is(.entry, .related-entry)[data-index="${index}"]`);

  /**
   * Flashes an entry, scrolls it into view if needed, and moves keyboard focus to it
   * (or, with focusField, into its first text box, ready to type).
   */
  function highlightEntry(index, { focusField = false } = {}) {
    const element = entryElement(index);
    if (!element) return;

    element.classList.add('is-changed');
    element.scrollIntoView({ block: 'nearest' });
    const firstBox = focusField && element.querySelector(':scope > .entry-head [data-field="saraiki"]');
    (firstBox || element).focus({ preventScroll: true });
  }

  /**
   * Redraws the whole screen after the entries changed in a way that can move things around.
   * `changedIndex` is the entry to show the person (null if nothing remains to show).
   * Returns false if that entry is not in the current search results.
   */
  function refreshView(changedIndex = null, { focusField = false } = {}) {
    const openStates = readOpenStates();
    rebuildGroups();
    runSearch({ resetPage: false });

    let visible = true;
    const group = changedIndex === null ? null : state.groupOfEntry[changedIndex];
    if (group) {
      const position = state.results.indexOf(group);
      visible = position !== -1;
      if (visible) {
        state.page = Math.floor(position / GROUPS_PER_PAGE);
        // A changed related entry must not be hidden inside a collapsed list.
        if (changedIndex > group.start) openStates.set(group.head, true);
      }
    }

    renderPage(openStates);
    renderLetterRow();
    renderEditBar();

    if (group && visible) highlightEntry(changedIndex, { focusField });
    else dom.entryList.focus({ preventScroll: true });
    return visible;
  }

  const scrollToTop = () => dom.resultCount.scrollIntoView();

  function goToPage(page) {
    state.page = page;
    renderPage();
    scrollToTop();
  }

  function setEditMode(on) {
    state.editMode = on;
    dom.editToggle.setAttribute('aria-pressed', String(on));
    dom.editBar.hidden = !on;
    dom.entryList.classList.toggle('is-editing', on);
    renderPage(readOpenStates());
  }


  /* ==========================================================================
   * 6. Editing
   *
   * Every edit, addition and deletion is a "change": starting at `index`, remove
   * the entries in `removed` and put the entries in `added` in their place.
   *     edit entry 7    { index: 7, removed: [old],       added: [new] }
   *     add after 7     { index: 8, removed: [],          added: [new] }
   *     delete 7..9     { index: 7, removed: [a, b, c],   added: [] }
   * Undo applies the reverse change, so undo, redo and drafts need no special cases.
   * ======================================================================= */

  const freezeEntry = entry => Object.freeze(entry);

  const reverse = ({ index, removed, added }) => ({ index, removed: added, added: removed });

  const indexToShowAfter = change => (change.added.length ? change.index : null);

  function applyChange({ index, removed, added }) {
    state.entries.splice(index, removed.length, ...added);
  }

  function recordChange(change) {
    applyChange(change);
    state.undoStack.push(change);
    state.redoStack.length = 0;
  }

  /**
   * Makes a change that can move things around (adding, deleting, regrouping):
   * redraws the page, shows the changed entry, and tells the person what happened.
   */
  function commit(change, { message = '', focusField = false } = {}) {
    recordChange(change);
    const visible = refreshView(indexToShowAfter(change), { focusField });
    saveDraft();
    if (message) {
      showToast(visible ? message : `${message} It doesn\u2019t match the current search.`, { withUndo: true });
    }
  }

  /**
   * Makes a change to the text of one entry. The page is not redrawn, so the cursor and
   * scroll position stay exactly where they are; only the search data behind it is updated.
   */
  function commitInPlace(change) {
    recordChange(change);

    const { index } = change;
    const [before] = change.removed;
    const [after] = change.added;
    const group = state.groupOfEntry[index];

    group.head = state.entries[group.start];
    addSearchText(group, state.entries);

    if (index === group.start && (before.saraiki !== after.saraiki || before.definition !== after.definition)) {
      state.letters = findLetters(state.groups);
      renderLetterRow();
    }
    if (before.pos !== after.pos) fillPartOfSpeechOptions();

    updateUnfinishedMark(index);
    renderEditBar();
    saveDraft();
  }

  /** Shows or hides the "add a headword and a definition" note and red edge on one entry. */
  function updateUnfinishedMark(index) {
    const element = entryElement(index);
    if (!element) return;
    const unfinished = isIncomplete(state.entries[index]);
    element.classList.toggle('is-incomplete', unfinished);
    element.querySelector(':scope > .entry-note').hidden = !unfinished;
  }

  function undo() {
    const change = state.undoStack.pop();
    if (!change) return;

    const inverse = reverse(change);
    applyChange(inverse);
    state.redoStack.push(change);

    hideToast();
    refreshView(indexToShowAfter(inverse));
    saveDraft();
  }

  function redo() {
    const change = state.redoStack.pop();
    if (!change) return;

    applyChange(change);
    state.undoStack.push(change);

    hideToast();
    refreshView(indexToShowAfter(change));
    saveDraft();
  }

  function discardAll() {
    const count = state.undoStack.length;
    if (!count) return;
    const question = `Discard all ${plural(count, 'edit', 'edits')}? Redo can bring them back until you leave this page.`;
    if (!window.confirm(question)) return;

    while (state.undoStack.length) {
      const change = state.undoStack.pop();
      applyChange(reverse(change));
      state.redoStack.push(change);
    }

    hideToast();
    fillPartOfSpeechOptions();
    refreshView();
    saveDraft();
  }

  /* ---- Download ---------------------------------------------------------- */

  function hasUndownloadedEdits() {
    const latest = state.undoStack[state.undoStack.length - 1] ?? null;
    return latest !== null && latest !== state.downloadedChange;
  }

  /** Saves the entries as a JSON file, laid out like the original (2-space indent, no trailing newline). */
  function downloadJson() {
    if (countIncompleteEntries() > 0) return;   // the button is disabled then; this is a safety net

    const json = JSON.stringify(state.entries, null, 2);

    const link = document.createElement('a');
    link.href = URL.createObjectURL(new Blob([json], { type: 'application/json' }));
    link.download = state.fileName;
    document.body.append(link);
    link.click();
    link.remove();
    setTimeout(() => URL.revokeObjectURL(link.href), 60000);

    state.downloadedChange = state.undoStack[state.undoStack.length - 1] ?? null;
    renderEditBar();
  }

  /* ---- Drafts -------------------------------------------------------------
   * The list of changes is saved in this browser after every edit, so closing the tab
   * (or the phone discarding it in the background) loses nothing. On the next visit the
   * changes are replayed onto the freshly loaded file. The draft is only used if the
   * file is unchanged, which is checked with a fingerprint; once you replace the file
   * with your downloaded version the old draft simply stops matching.
   * ----------------------------------------------------------------------- */

  /** A short hash of the entries (FNV-1a). Only used to tell whether a draft belongs to this data. */
  function fingerprintOf(entries) {
    const text = JSON.stringify(entries);
    let hash = 2166136261;
    for (let i = 0; i < text.length; i++) {
      hash ^= text.charCodeAt(i);
      hash = Math.imul(hash, 16777619);
    }
    return `${entries.length}-${(hash >>> 0).toString(16)}`;
  }

  function saveDraft() {
    try {
      if (state.undoStack.length === 0) {
        localStorage.removeItem(DRAFT_STORAGE_KEY);
      } else {
        localStorage.setItem(DRAFT_STORAGE_KEY, JSON.stringify({ base: state.fingerprint, changes: state.undoStack }));
      }
      state.draftSaved = true;
    } catch (error) {
      // Storage is full or blocked. Edits still work; the person is warned before leaving the page.
      state.draftSaved = false;
    }
  }

  const sameJson = (a, b) => JSON.stringify(a) === JSON.stringify(b);

  /** True if the change can be applied to `entries`: the entries it removes must really be there. */
  function changeFits(entries, change) {
    const { index, removed, added } = change;
    if (!Number.isInteger(index) || index < 0 || index > entries.length) return false;
    if (!Array.isArray(removed) || !Array.isArray(added)) return false;
    return removed.every((entry, i) => entries[index + i] && sameJson(entries[index + i], entry));
  }

  /** Replays a saved draft onto the loaded entries. Returns how many changes were restored. */
  function restoreDraft() {
    let draft;
    try {
      draft = JSON.parse(localStorage.getItem(DRAFT_STORAGE_KEY));
    } catch (error) {
      return 0;
    }
    if (!draft || draft.base !== state.fingerprint || !Array.isArray(draft.changes)) return 0;

    const entries = state.entries.slice();
    for (const change of draft.changes) {
      if (!changeFits(entries, change)) return 0;   // does not match this data: ignore the whole draft
      change.removed.forEach(freezeEntry);
      entries.splice(change.index, change.removed.length, ...change.added.map(freezeEntry));
    }

    state.entries = entries;
    state.undoStack = draft.changes;
    return draft.changes.length;
  }

  function warnBeforeLeaving(event) {
    if (!state.draftSaved && hasUndownloadedEdits()) {
      event.preventDefault();
      event.returnValue = '';
    }
  }


  /* ==========================================================================
   * 7. Editing in place
   *
   * In edit mode each piece of text is a text box. A box saves when you leave it
   * (Tab, click elsewhere, or Enter), Escape puts the old text back, and Undo
   * reverses the save. Add and Delete are buttons under each entry.
   * ======================================================================= */

  /** Reads a box and turns what was typed into the value the entry stores. Returns { value } or { error }. */
  function readField(name, element) {
    if (name === 'related') return { value: element.checked };

    const text = tidy(element.value);
    if (name === 'definition') return { value: text };
    if (name === 'page') {
      return /^\d+$/.test(text) && Number(text) >= 1
        ? { value: Number(text) }
        : { error: 'The page must be a whole number, 1 or higher.' };
    }
    return { value: text || null };   // Saraiki, roman, part of speech: empty means "none"
  }

  /** Puts the entry's stored value into a box. */
  function showFieldValue(element, entry) {
    const name = element.dataset.field;
    if (name === 'related') element.checked = entry.related;
    else element.value = entry[name] ?? '';
    if (element.matches('textarea')) fitTextareas(element);
  }

  /** What the person is told when an entry is made related, or made a headword again. */
  function relatedMessage(index, entry) {
    if (!entry.related) return `Made ${describe(entry)} a headword.`;
    return `Made ${describe(entry)} a related entry of ${describe(state.groupOfEntry[index - 1].head)}.`;
  }

  /** A box lost focus with a new value (or a checkbox was ticked): save it. */
  function onFieldChange(event) {
    const element = event.target;
    const name = element.dataset.field;
    if (!name) return;

    const index = Number(element.dataset.index);
    const entry = state.entries[index];
    const { value, error } = readField(name, element);

    // Something the entry cannot take: put the old value back and say why.
    const problem = error
      || (name === 'related' && value && index === 0 ? 'The first entry in the dictionary can\u2019t be a related entry.' : '');
    if (problem) {
      showFieldValue(element, entry);
      showToast(problem);
      return;
    }

    // Nothing changed (maybe only stray spaces were removed): just show the tidied text.
    if (value === entry[name]) {
      showFieldValue(element, entry);
      return;
    }

    const after = freezeEntry({ ...entry, [name]: value });
    const change = { index, removed: [entry], added: [after] };

    if (name === 'related') {
      commit(change, { message: relatedMessage(index, after) });   // regroups, so the page is redrawn
    } else {
      commitInPlace(change);
      showFieldValue(element, after);
    }
  }

  function onFieldKeydown(event) {
    const element = event.target;
    if (!element.dataset.field) return;

    if (event.key === 'Escape') {
      showFieldValue(element, state.entries[Number(element.dataset.index)]);
      element.blur();
    } else if (event.key === 'Enter' && element.matches('textarea') && !event.isComposing) {
      event.preventDefault();   // a definition is one paragraph, so Enter saves it instead of adding a line
      element.blur();
    }
  }

  /** Adds an empty entry after a group and puts the cursor in it. `related` makes it join that group. */
  function addBlankEntry(anchorIndex, related) {
    const index = state.groupOfEntry[anchorIndex].end;
    const entry = freezeEntry({
      page: state.entries[index - 1].page,
      saraiki: null,
      roman: null,
      pos: null,
      definition: '',
      related,
    });

    dom.search.value = '';   // show the new entry in its place in the dictionary, not in search results
    commit({ index, removed: [], added: [entry] }, { focusField: true });
  }

  /** Deletes an entry. Deleting a headword deletes its related entries with it. */
  function deleteEntry(index) {
    const group = state.groupOfEntry[index];
    const count = index === group.start ? group.end - group.start : 1;
    const removed = state.entries.slice(index, index + count);

    const alsoRemoved = count > 1 ? ` and ${plural(count - 1, 'related entry', 'related entries')}` : '';
    commit({ index, removed, added: [] }, { message: `Deleted ${describe(removed[0])}${alsoRemoved}.` });
  }

  /** What each button under an entry does. The argument is the entry's index. */
  const entryActions = {
    'add-related': index => addBlankEntry(index, true),
    'add-below': index => addBlankEntry(index, false),
    'delete': index => deleteEntry(index),
  };

  function onEntryListClick(event) {
    const button = event.target.closest('button[data-action]');
    if (button) entryActions[button.dataset.action](Number(button.dataset.index));
  }


  /* ==========================================================================
   * 8. Toast messages
   * ======================================================================= */

  let toastTimer = 0;

  /** Shows a short message at the bottom of the screen, optionally with an Undo button. */
  function showToast(message, { withUndo = false } = {}) {
    clearTimeout(toastTimer);

    const toast = document.createElement('div');
    toast.className = 'toast';

    const text = document.createElement('span');
    text.textContent = message;
    toast.append(text);

    if (withUndo) {
      const undoButton = document.createElement('button');
      undoButton.type = 'button';
      undoButton.textContent = 'Undo';
      undoButton.addEventListener('click', undo);
      toast.append(undoButton);
    }

    dom.toastRegion.replaceChildren(toast);
    toastTimer = setTimeout(hideToast, TOAST_DURATION_MS);
  }

  function hideToast() {
    clearTimeout(toastTimer);
    dom.toastRegion.replaceChildren();
  }


  /* ==========================================================================
   * 9. Loading and start-up
   * ======================================================================= */

  /** Takes the parsed JSON, builds everything, and shows the first page. */
  function start(data, fileName) {
    const isObject = value => value !== null && typeof value === 'object' && !Array.isArray(value);
    if (!Array.isArray(data) || !data.every(isObject)) throw new Error('Expected a list of entries.');

    state.fileName = fileName;
    state.entries = data.map(freezeEntry);
    state.undoStack = [];
    state.redoStack = [];
    state.downloadedChange = null;
    state.fingerprint = fingerprintOf(state.entries);

    const restored = restoreDraft();

    rebuildGroups();
    runSearch({ resetPage: true });
    fillPartOfSpeechOptions();
    renderLetterRow();
    renderPage();
    renderEditBar();
    dom.editToggle.disabled = false;

    if (restored) {
      setEditMode(true);
      showToast(`Restored ${plural(restored, 'unsaved edit', 'unsaved edits')} from your last visit.`);
    }
  }

  async function loadFromUrl() {
    dom.resultCount.textContent = 'Loading the dictionary\u2026';
    try {
      const response = await fetch(DATA_URL, { cache: 'no-cache' });
      if (!response.ok) throw new Error(`HTTP ${response.status}`);
      start(await response.json(), state.fileName);
    } catch (error) {
      console.error(error);
      showLoadError();
    }
  }

  /** Browsers refuse to fetch files when a page is opened straight from disk, so offer a file picker. */
  function showLoadError() {
    dom.resultCount.textContent = '';
    dom.entryList.innerHTML = `
      <div class="load-error">
        <p>Couldn\u2019t load <code>${escapeHtml(DATA_URL)}</code>. If you opened this page straight from
           your computer, your browser blocks that. Choose the file instead:</p>
        <input type="file" id="data-file" accept=".json,application/json" aria-label="Choose the dictionary JSON file">
      </div>`;
    byId('data-file').addEventListener('change', loadFromFile);
  }

  async function loadFromFile(event) {
    const file = event.target.files[0];
    if (!file) return;
    try {
      start(JSON.parse(await file.text()), file.name);
    } catch (error) {
      console.error(error);
      dom.resultCount.textContent = 'That file is not a dictionary JSON file.';
    }
  }

  function onLetterClick(event) {
    const button = event.target.closest('button');
    if (!button) return;

    dom.search.value = '';
    runSearch({ resetPage: false });
    const group = state.groups[Number(button.dataset.group)];
    state.page = Math.floor(Number(button.dataset.group) / GROUPS_PER_PAGE);
    renderPage();
    (entryElement(group.start) || dom.resultCount).scrollIntoView();   // land on the letter's own entry
  }

  function bindEvents() {
    // Browsing
    dom.search.addEventListener('input', () => {
      runSearch({ resetPage: true });
      renderPage();
    });
    dom.searchOptions.addEventListener('change', event => {
      readSearchOptions(event.target);
      runSearch({ resetPage: true });
      renderPage();
    });
    dom.prevPage.addEventListener('click', () => goToPage(state.page - 1));
    dom.nextPage.addEventListener('click', () => goToPage(state.page + 1));
    dom.pageNumber.addEventListener('change', () => goToPage((Number(dom.pageNumber.value) || 1) - 1));
    dom.letterRow.addEventListener('click', onLetterClick);

    // Editing
    dom.editToggle.addEventListener('click', () => setEditMode(!state.editMode));
    dom.undoButton.addEventListener('click', undo);
    dom.redoButton.addEventListener('click', redo);
    dom.downloadButton.addEventListener('click', downloadJson);
    dom.discardButton.addEventListener('click', discardAll);

    // Editing in place (one listener on the list covers every box and button)
    dom.entryList.addEventListener('click', onEntryListClick);
    dom.entryList.addEventListener('change', onFieldChange);
    dom.entryList.addEventListener('keydown', onFieldKeydown);
    dom.entryList.addEventListener('input', event => {
      if (event.target.matches('textarea')) fitTextareas(event.target);
    });
    // "toggle" does not bubble, so listen while it travels down. Boxes in a closed list cannot be measured until it opens.
    dom.entryList.addEventListener('toggle', event => {
      if (event.target.open) fitTextareas(event.target);
    }, true);

    window.addEventListener('resize', queueFit);
    document.fonts?.addEventListener('loadingdone', queueFit);
    document.fonts?.ready.then(queueFit);

    // Leaving a box saves it. When the page is hidden (switching apps, locking the phone) that has to happen now.
    document.addEventListener('visibilitychange', () => {
      if (document.hidden) document.activeElement?.blur?.();
    });
    window.addEventListener('beforeunload', warnBeforeLeaving);
  }

  bindEvents();
  readSearchOptions();   // a browser may restore the ticked boxes after a reload
  loadFromUrl();

})();
