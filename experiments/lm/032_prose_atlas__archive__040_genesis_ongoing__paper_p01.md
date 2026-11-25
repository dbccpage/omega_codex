# prose bundle for atlas/archive/040_genesis_ongoing/paper

Part 1. Unique sources: 3.

## `atlas/archive/040_genesis_ongoing/paper/change_log.md`

- original: `atlas/archive/040_genesis_ongoing/paper/change_log.md`
- sha256: `f17affb6bcb8d5abad3d6a85ed5ac506277e4986d5ae1910c614e0e0b091c601`
- words: 4003

```markdown
# Change log

Each material change, and its reason. Newest last. Commits are on the branch
the run started on; nothing was pushed.

1. **`run_contract.md` written and committed before anything else.**
   Reason: required by `prompt/prompt.md`.

2. **`lean4/lakefile.toml`: added a `lean_lib` target and `defaultTargets`.**
   Reason: the file as found declared only the Mathlib requirement, so
   `lake build` had nothing of this repository to build.

3. **`lean4/.lake/packages` is a local junction to the packages fetched before
   the run in the main checkout.** Reason: no network; `.lake/` is ignored by
   git, so nothing of it is committed.

4. **`pyproject.toml` at the root (tool configuration only); the Python package
   is `code/xry`, not `code`.** Reason: a package named `code` would shadow the
   standard library module `code`, which the test runner imports.

5. **`.gitattributes`: `evidence/** -text`.** Reason: evidence files are hashed
   in `evidence/MANIFEST.sha256`; line-ending conversion would break the hashes.

6. **Reading of "build structure": two readings tried and dropped, a third
   kept (C7).** Dropped: "perform the change, then repair the state" — from a
   state with `xrx` only a removal restores legality (D5), so building could
   never replace removal. Dropped as the only reading: "build until the change
   is unobstructed" — never succeeds for adding `xrx` (D4), and for an
   identification only removal succeeds (D5). Kept: the build stands in for the
   obstructed change (identifying the added terms back gives its would-be
   outcome). Reason for tolerating a choice here: D10 shows the results do not
   depend on it.

7. **The exploration spreads along unobstructed changes and checks answers
   afterwards, instead of spreading along answers too.** Reason: an answer
   performs several changes; spreading along it would give rounds that mix two
   ways of counting. With D10 nothing is lost, and the check
   (`check_answers`) verifies that for every obstructed attempt.

8. **Two readings of sameness carried through every computation** (not one,
   as first drafted). Reason: the literal reading of G12 (any rewriting) makes
   `arb` alone and `bra` alone the same result, while G11 compares results with
   a given that names `a` and `b`; neither reading could be eliminated.

9. **Lean, `Cost.lean`: destroyed givens rewritten through a helper `miss` and
   case lemmas.** Reason: the first version (nested `if`, `split_ifs`, `omega`)
   did not close four goals. Statements unchanged.

10. **Lean target 6 of the plan (the upper bound) was reached**, so D8 is in
    Lean in both directions for states written with `a = 0`, `b ∈ {0, 1}`. The
    remaining gap (invariance under rewriting) is recorded as open O3 rather
    than hidden.

11. **Incident: wrong Lean toolchain.** `lake -d lean4 build` run from the
    repository root used elan's default toolchain (4.34.0), not the pinned
    4.33.1 (the `lean-toolchain` file is inside `lean4/`). Lake began
    rebuilding dependencies in the shared package folder with the wrong
    compiler and failed. Repair: rebuilt with
    `lake +leanprover/lean4:v4.33.1 -d lean4 build`; 304 dependency modules were
    rebuilt with the pinned compiler, Mathlib itself was not, and the build
    completed (3008 jobs). All later builds name the toolchain or run inside
    `lean4/`. Noted in `research/notes.md` §5.

12. **Launchers `code/generate.py`, `code/lean_report.py`; coverage measured on
    all of `code/`.** Reason: run the generators without setting
    `PYTHONPATH`; the task asks for coverage of `code/`, not of the package
    only. Coverage went from 100 % / 100 % on `code/xry` to 100.00 % line,
    99.28 % branch on `code/` (the two untaken branches are the launchers'
    "imported, not run" side).

13. **`evidence/given.json` gained `builds_answering_xrx_on_one_term`.**
    Reason: D11's remark (the one-term builds of `xrx` are, up to FREE
    sameness, the two beginnings) needed computed support.

14. **Paper, D3: "603 writings" corrected to "69 legal states".** Reason: the
    first number was wrong (1 + 4 + 64 = 69 legal states written on 1–3 terms).

15. **`run_contract.md`: a "How to run" section appended.** Reason: the commands
    changed (items 11, 12). The plan and stopping conditions are unchanged.

16. **Not in the repository:** `.claude/settings.local.json` (ignored by git)
    received an allow-list for the commands used here, at the user's request
    during the run. The checked-in `.claude/settings.json`, including its
    network denials, was not touched.

## Operator corrections at review (2026-09-18)

Made by the operator while reviewing the branch, after the run; not by the run.
Each corrects a statement, narrows a claim to its evidence, or makes a check
enforce what the paper already asserted. None adds a result, a proof, or a
reading of the seed.

17. **Records.** Item 16's last sentence does not hold for the branch: operator
    commit `b335f95` (00:55, between the plan commit and the first code commit)
    changed `.claude/settings.json` during the run, adding `defaultMode:
    bypassPermissions` and an allow-list of tools. The header's "nothing was
    pushed" held when written; the branch was pushed at the user's request after
    the run. `run_contract.md` "How to run" gains `--check` (item 19).

18. **Claims narrowed to their evidence** (paper and ledger):
    - N4: the first rounds differ by beginning (1, 2, 1, 1 without `bra`;
      1, 3, 1, 2 with it), as `evidence/follows_*.csv` records.
    - D5, R3: the Lean statements are for one change; the step to a sequence of
      changes is the paper's argument. New open item O6.
    - D7 and §0, §9: "the one thing that cannot be undone" / "the only
      irreversible event" withdrawn to "cannot be undone": nothing cited proves
      that every other change can be undone.
    - D9, D10: names in other places, and the removal answer when only `vru` is
      asserted, rest on the rewriting step (O3), not on Lean.
    - D10: the computed check covers the answers within the bound; those beyond
      it belong to the frontier and are not checked.
    - D11: `build_needs_term_and_assertion` shows a new assertion mentioning a
      term outside the old terms, not that the build has a new term; the test
      of `3 · 2^d` covers one state and not completeness.
    - D12 (iii), §6, K4: the frontier has `1 + N` leaving attempts and
      `1 + 2N` entries per state (57 648 / 105 688 FREE, 14 320 / 25 776
      ANCHORED); the numbers 105 688 and 25 776 had been called attempts.
    - C3: harmless for results and fewest changes; not claimed for answers.
    - C6, §6: the protocol as run — each result's changes attempted once, in
      the round after it is first reached, fewest additions first within the
      result. The results do not depend on this.
    - C7: "declare which" is stated as read (all answers recorded with their
      kind, all kept); the dropped readings cite D4, D5, not `research/`.
    - §7: "remove the obstruction" for `xrx` is eliminated under C7's reading;
      multiplicity is open, not eliminated. N7 given witnesses; its finiteness
      part is derived (D6), not "does not follow". §6: the count of results in
      which every identification is obstructed is of results with at least two
      terms. §2: "added to what is given" is counted against `a`, `b`, `arb`
      for both beginnings. D12, §6: the independent count is named by what it
      counts. §9: `research/notes.md` is marked as not evidence. Ledger:
      falsifiers for R1–R7.

19. **Checks made to enforce what was asserted** (`code/`, `tests/`):
    - `code/xry/leanreport.py` refuses the report when the build warns of
      `sorry` or a `#print axioms` line lists anything outside `propext`,
      `Classical.choice`, `Quot.sound`; its scan also sees `sorryAx` and axioms
      after attributes and modifiers; Lean's output is decoded as UTF-8 (the
      Windows default code page cannot decode it).
    - `python code/generate.py --check` compares `evidence/` with a fresh
      regeneration in both directions (K7).
    - The generator's pass line now also requires a non-empty comparison with
      the unbounded counts, the frontier's `1 + 2N` entries, no disagreement in
      the FREE closed form, and no listed build that is not a build; the last
      two were `assert` statements, skipped under `python -O`. `--rounds`
      below the bound no longer indexes past the run.
    - `summary.json` gains `frontier_entries`,
      `frontier_entries_are_1_plus_2N_per_state_with_N_terms`,
      `free_cost_closed_form_mismatches`, `listed_builds_that_are_not_builds`;
      `frontier_attempts` now counts attempts. No other evidence file changed.
    - `pytest` writes `coverage.json` for `code/xry/gate.py`, which checks the
      two rates separately (`--cov-fail-under` checks one combined figure).
    - A `lean-toolchain` at the repository root, a copy of
      `lean4/lean-toolchain`, so `lake` run from the root uses the pinned
      toolchain (item 11).

## Changes made during the second derivation (`prompt/second/`)

20. **`lean4/lakefile.toml`: a second library target `Second` and
    `defaultTargets = ["H3V7N5QF", "Second"]`.** Made by the second
    derivation. Not a defect correction: it is the build configuration of the
    shared Lake package, and the only first-derivation file the second
    derivation touched; recorded here as `prompt/second/prompt.md` requires
    for any change to a first-derivation file. Nothing in `lean4/H3V7N5QF/`,
    `code/xry/`, `tests/test_*.py` (first set), `paper/paper.md`,
    `paper/claim_ledger.md` or `evidence/` changed. After the edit
    `python code/generate.py --check` matched and `python code/lean_report.py`
    rewrote `evidence/lean_axioms.txt` byte-identically (its build now also
    compiles `lean4/Second/`; its report still prints the first library's
    axioms only). The second derivation's own changes are logged in
    `paper/second/change_log.md`.

## Changes made during the third derivation (`prompt/third/`)

21. **`lean4/lakefile.toml`: a third library target `Third` and
    `defaultTargets = ["H3V7N5QF", "Second", "Third"]`.** Made by the third
    derivation. Not a defect correction: it is the build configuration of the
    shared Lake package, and the only first-derivation file the third
    derivation touched; recorded here as `prompt/third/prompt.md` requires for
    any change to a first- or second-derivation file (no second-derivation
    file changed). Nothing in `lean4/H3V7N5QF/`, `lean4/Second/`, `code/xry/`,
    `code/second/`, the first or second test sets, the earlier papers,
    ledgers, `evidence/` or `evidence/second/` changed. After the edit
    `python code/generate.py --check` and `python code/generate_second.py
    --check` matched, and `python code/lean_report.py` and
    `python code/lean_report_second.py` rewrote their reports byte-identically
    (their builds now also compile `lean4/Third/`; each report still prints
    its own library's axioms only). The third derivation's own changes are
    logged in `paper/third/change_log.md`.

## Changes made during the fourth derivation (`prompt/fourth/`)

22. **`lean4/lakefile.toml`: a fourth library target `Fourth` and
    `defaultTargets = ["H3V7N5QF", "Second", "Third", "Fourth"]`.** Made by
    the fourth derivation. Not a defect correction: it is the build
    configuration of the shared Lake package, and the only earlier-derivation
    file the fourth derivation touched; recorded here as
    `prompt/fourth/prompt.md` requires for any change to an earlier
    derivation's file. Nothing in `lean4/H3V7N5QF/`, `lean4/Second/`,
    `lean4/Third/`, `code/xry/`, `code/second/`, `code/third/`, the earlier
    test sets, the earlier papers, ledgers, `evidence/`, `evidence/second/` or
    `evidence/third/` changed. The first and second derivations' `--check`
    were re-run after the edit and matched; the third's `--check` and the
    three earlier Lean reports were stopped by the environment before they
    finished and not repeated (`paper/fourth/change_log.md`, item 13); the
    fourth's Lean report built all four libraries. The fourth derivation's own
    changes are logged in `paper/fourth/change_log.md`.

## Changes made during the fifth derivation (`prompt/fifth/`)

23. **`lean4/lakefile.toml`: a fifth library target `Fifth` and
    `defaultTargets = ["H3V7N5QF", "Second", "Third", "Fourth", "Fifth"]`.**
    Made by the fifth derivation. Not a defect correction: it is the build
    configuration of the shared Lake package, and the only earlier-derivation
    file the fifth derivation touched; recorded here as
    `prompt/fifth/prompt.md` requires for any change to an earlier
    derivation's file. Nothing in `lean4/H3V7N5QF/`, `lean4/Second/`,
    `lean4/Third/`, `lean4/Fourth/`, `code/xry/`, `code/second/`,
    `code/third/`, `code/fourth/`, the earlier test sets, the earlier papers,
    ledgers, `evidence/`, `evidence/second/`, `evidence/third/` or
    `evidence/fourth/` changed. The four earlier `--check`s and the four
    earlier Lean reports were re-run after the edit (`paper/fifth/change_log.md`,
    items 12 and 15). The fifth derivation's own changes are logged in
    `paper/fifth/change_log.md`.

## Changes made during the sixth derivation (`prompt/sixth/`)

24. **`lean4/lakefile.toml`: a sixth library target `Sixth` and
    `defaultTargets = ["H3V7N5QF", "Second", "Third", "Fourth", "Fifth",
    "Sixth"]`.** Made by the sixth derivation. Not a defect correction: it is
    the build configuration of the shared Lake package, and the only
    earlier-derivation file the sixth derivation touched; recorded here as
    `prompt/sixth/prompt.md` requires for any change to an earlier
    derivation's file. Nothing in `lean4/H3V7N5QF/`, `lean4/Second/`,
    `lean4/Third/`, `lean4/Fourth/`, `lean4/Fifth/`, `code/xry/`,
    `code/second/`, `code/third/`, `code/fourth/`, `code/fifth/`, the earlier
    test sets, the earlier papers, ledgers, `evidence/`, `evidence/second/`,
    `evidence/third/`, `evidence/fourth/` or `evidence/fifth/` changed. The
    five earlier `--check`s and the five earlier Lean reports were re-run
    after the edit (`paper/sixth/change_log.md`, items 13 and 15). The sixth
    derivation's own changes are logged in `paper/sixth/change_log.md`.

## Changes made during the seventh derivation (`prompt/seventh/`)

25. **`lean4/lakefile.toml`: a seventh library target `Seventh` and
    `defaultTargets = ["H3V7N5QF", "Second", "Third", "Fourth", "Fifth",
    "Sixth", "Seventh"]`.** Made by the seventh derivation. Not a defect
    correction: it is the build configuration of the shared Lake package,
    and the only earlier-derivation file the seventh derivation touched;
    recorded here as `prompt/seventh/prompt.md` requires for any change to
    an earlier derivation's file. Nothing in `lean4/H3V7N5QF/`,
    `lean4/Second/`, `lean4/Third/`, `lean4/Fourth/`, `lean4/Fifth/`,
    `lean4/Sixth/`, `code/xry/`, `code/second/`, `code/third/`,
    `code/fourth/`, `code/fifth/`, `code/sixth/`, the earlier test sets, the
    earlier papers, ledgers, `evidence/`, `evidence/second/`,
    `evidence/third/`, `evidence/fourth/`, `evidence/fifth/` or
    `evidence/sixth/` changed. The six earlier `--check`s and the six earlier
    Lean reports were re-run after the edit (`paper/seventh/change_log.md`).
    The seventh derivation's own changes are logged in
    `paper/seventh/change_log.md`.

## Changes made during the eighth derivation (`prompt/eighth/`)

26. **`lean4/lakefile.toml`: an eighth library target `Eighth` and
    `defaultTargets = ["H3V7N5QF", "Second", "Third", "Fourth", "Fifth",
    "Sixth", "Seventh", "Eighth"]`.** Made by the eighth derivation. Not a
    defect correction: it is the build configuration of the shared Lake
    package, and the only earlier-derivation file the eighth derivation
    touched; recorded here as `prompt/eighth/prompt.md` requires for any
    change to an earlier derivation's file. Nothing in `lean4/H3V7N5QF/`,
    `lean4/Second/`, `lean4/Third/`, `lean4/Fourth/`, `lean4/Fifth/`,
    `lean4/Sixth/`, `lean4/Seventh/`, `code/xry/`, `code/second/`,
    `code/third/`, `code/fourth/`, `code/fifth/`, `code/sixth/`,
    `code/seventh/`, the earlier test sets, the earlier papers, ledgers,
    `evidence/`, `evidence/second/`, `evidence/third/`, `evidence/fourth/`,
    `evidence/fifth/`, `evidence/sixth/` or `evidence/seventh/` changed. The
    seven earlier `--check`s and the seven earlier Lean reports were re-run
    after the edit (`paper/eighth/change_log.md`). The eighth derivation's
    own changes are logged in `paper/eighth/change_log.md`.

## Changes made during the ninth derivation (`prompt/ninth/`)

27. **`lean4/lakefile.toml`: a ninth library target `Ninth` and
    `defaultTargets = ["H3V7N5QF", "Second", "Third", "Fourth", "Fifth",
    "Sixth", "Seventh", "Eighth", "Ninth"]`.** Made by the ninth derivation.
    Not a defect correction: it is the build configuration of the shared Lake
    package, and the only earlier-derivation file the ninth derivation
    touched; recorded here as `prompt/ninth/prompt.md` requires for any
    change to an earlier derivation's file. Nothing in `lean4/H3V7N5QF/`,
    `lean4/Second/`, `lean4/Third/`, `lean4/Fourth/`, `lean4/Fifth/`,
    `lean4/Sixth/`, `lean4/Seventh/`, `lean4/Eighth/`, `code/xry/`,
    `code/second/`, `code/third/`, `code/fourth/`, `code/fifth/`,
    `code/sixth/`, `code/seventh/`, `code/eighth/`, the earlier test sets, the
    earlier papers, ledgers, `evidence/`, `evidence/second/`,
    `evidence/third/`, `evidence/fourth/`, `evidence/fifth/`,
    `evidence/sixth/`, `evidence/seventh/` or `evidence/eighth/` changed.
    The eight earlier `--check`s (`python code/generate.py --check` through
    `python code/generate_eighth.py --check`) and the eight earlier Lean
    reports (`python code/lean_report.py` through
    `python code/lean_report_eighth.py`) were re-run after the ninth library
    was added; each `--check` matched a fresh regeneration and each Lean
    report rewrote its axiom file byte-identically. The ninth derivation's
    own changes are logged in `paper/ninth/change_log.md`.

## Changes made during the tenth derivation (`prompt/tenth/`)

28. **`lean4/lakefile.toml`: a tenth library target `Tenth` and
    `defaultTargets = ["H3V7N5QF", "Second", "Third", "Fourth", "Fifth",
    "Sixth", "Seventh", "Eighth", "Ninth", "Tenth"]`.** Made by the tenth
    derivation. Not a defect correction: it is the build configuration of
    the shared Lake package, and the only earlier-derivation file the tenth
    derivation touched; recorded here as `prompt/tenth/prompt.md` requires
    for any change to an earlier derivation's file. Nothing in
    `lean4/H3V7N5QF/` … `lean4/Ninth/`, `code/xry/` … `code/ninth/`, the
    earlier test sets, the earlier papers, ledgers, or `evidence/` through
    `evidence/ninth/` was modified. The tenth derivation's own changes are
    logged in `paper/tenth/change_log.md`.

## Changes made during the eleventh derivation (`prompt/eleventh/`)

29. **`lean4/lakefile.toml`: an eleventh library target `Eleventh` and
    `defaultTargets = [..., "Tenth", "Eleventh"]`.** Made by the eleventh
    derivation. Not a defect correction: it is the build configuration of
    the shared Lake package, and the only earlier-derivation file the
    eleventh derivation touched; recorded here as
    `prompt/eleventh/prompt.md` requires for any change to an earlier
    derivation's file. Nothing in `lean4/H3V7N5QF/` … `lean4/Tenth/`,
    `code/xry/` … `code/tenth/`, the earlier test sets, the earlier papers,
    ledgers, or `evidence/` through `evidence/tenth/` was modified. The
    eleventh derivation's own changes are logged in
    `paper/eleventh/change_log.md`.

## Changes made during the twelfth derivation (`prompt/twelfth/`)

30. **`lean4/lakefile.toml`: a twelfth library target `Twelfth` and
    `defaultTargets = [..., "Eleventh", "Twelfth"]`.** Made by the twelfth
    derivation. Not a defect correction: it is the build configuration of
    the shared Lake package, and the only earlier-derivation file the
    twelfth derivation touched; recorded here as
    `prompt/twelfth/prompt.md` requires for any change to an earlier
    derivation's file. Nothing in `lean4/H3V7N5QF/` … `lean4/Eleventh/`,
    `code/xry/` … `code/eleventh/`, the earlier test sets, the earlier papers,
    ledgers, or `evidence/` through `evidence/eleventh/` was modified. The
    twelfth derivation's own changes are logged in
    `paper/twelfth/change_log.md`.

## Changes made during the thirteenth derivation (`prompt/thirteenth/`)

31. **`lean4/lakefile.toml`: a thirteenth library target `Thirteenth` and
    `defaultTargets = [..., "Twelfth", "Thirteenth"]`.** Made by the thirteenth
    derivation. Not a defect correction: it is the build configuration of
    the shared Lake package, and the only earlier-derivation file the
    thirteenth derivation touched; recorded here as
    `prompt/thirteenth/prompt.md` requires for any change to an earlier
    derivation's file. Nothing in `lean4/H3V7N5QF/` … `lean4/Twelfth/`,
    `code/xry/` … `code/twelfth/`, the earlier test sets, the earlier papers,
    ledgers, or `evidence/` through `evidence/twelfth/` was modified. The
    thirteenth derivation's own changes are logged in
    `paper/thirteenth/change_log.md`.

## Changes made during the fourteenth derivation (`prompt/fourteenth/`)

32. **`lean4/lakefile.toml`: a fourteenth library target `Fourteenth` and
    `defaultTargets = [..., "Thirteenth", "Fourteenth"]`.** Made by the fourteenth
    derivation. Not a defect correction: it is the build configuration of
    the shared Lake package, and the only earlier-derivation file the
    fourteenth derivation touched; recorded here as
    `prompt/fourteenth/prompt.md` requires for any change to an earlier
    derivation's file. Nothing in `lean4/H3V7N5QF/` … `lean4/Thirteenth/`,
    `code/xry/` … `code/thirteenth/`, the earlier test sets, the earlier papers,
    ledgers, or `evidence/` through `evidence/thirteenth/` was modified. The
    fourteenth derivation's own changes are logged in
    `paper/fourteenth/change_log.md`.

## Changes made during the fifteenth derivation (`prompt/fifteenth/`)

33. **`lean4/lakefile.toml`: a fifteenth library target `Fifteenth` and
    `defaultTargets = [..., "Fourteenth", "Fifteenth"]`.** Made by the fifteenth
    derivation. Not a defect correction: it is the build configuration of
    the shared Lake package, and the only earlier-derivation file the
    fifteenth derivation touched; recorded here as
    `prompt/fifteenth/prompt.md` requires for any change to an earlier
    derivation's file. Nothing in `lean4/H3V7N5QF/` … `lean4/Fourteenth/`,
    `code/xry/` … `code/fourteenth/`, the earlier test sets, the earlier papers,
    ledgers, or `evidence/` through `evidence/fourteenth/` was modified. The
    fifteenth derivation's own changes are logged in
    `paper/fifteenth/change_log.md`.


## Changes made during the sixteenth derivation (`prompt/sixteenth/`)

34. **`lean4/lakefile.toml`: a sixteenth library target `Sixteenth` and
    `defaultTargets = [..., "Fifteenth", "Sixteenth"]`.** Made by the sixteenth
    derivation. Not a defect correction: it is the build configuration of
    the shared Lake package, and the only earlier-derivation file the
    sixteenth derivation touched; recorded here as
    `prompt/sixteenth/prompt.md` requires for any change to an earlier
    derivation's file. Nothing in `lean4/H3V7N5QF/` … `lean4/Fifteenth/`,
    `code/xry/` … `code/fifteenth/`, the earlier test sets, the earlier papers,
    ledgers, or `evidence/` through `evidence/fifteenth/` was modified. The
    shared `ci/` gates gained a sixteenth panel and record noun, logged in
    `paper/sixteenth/change_log.md`, as are the sixteenth derivation's own
    changes.

## Changes made during the seventeenth derivation (`prompt/seventeenth/`)

35. **`lean4/lakefile.toml`: a seventeenth library target `Seventeenth` and
    `defaultTargets = [..., "Sixteenth", "Seventeenth"]`.** Made by the
    seventeenth derivation. Not a defect correction: it is the build
    configuration of the shared Lake package, and the only earlier-derivation
    file this derivation touched; recorded here as
    `prompt/seventeenth/prompt.md` requires for any change to an earlier
    derivation's file. Nothing in `lean4/H3V7N5QF/` … `lean4/Sixteenth/`,
    `code/xry/` … `code/sixteenth/`, the earlier test sets, the earlier papers,
    ledgers, or `evidence/` through `evidence/sixteenth/` was modified.

## Changes made during the nineteenth, twentieth, and twenty-first derivations

36. **`lean4/lakefile.toml`: library targets `Nineteenth`, `Twentieth`, and
    `Twentyfirst`, and the same three names on `defaultTargets`.** Made by
    this run. Not a defect correction: it is the build configuration of the
    shared Lake package. Each library imports `H3V7N5QF` only. Nothing in
    `lean4/H3V7N5QF/` … `lean4/Sixteenth/`, `code/xry/` … `code/sixteenth/`,
    the earlier test sets, the earlier papers, or `evidence/` through
    `evidence/sixteenth/` was modified. `ci/check_mutation_bite.py` gained
    one panel per derivation, logged in each paper's `change_log.md`.

37. **`lean4/lakefile.toml`: library target `Eighteenth`, and the name on
    `defaultTargets`** (missing from item 36, which the eighteenth's run
    preceded). Made by the eighteenth derivation, which imports `H3V7N5QF`
    only. `ci/check_mutation_bite.py` gained an eighteenth panel, logged in
    `paper/eighteenth/change_log.md`.

38. **Review of the eighteenth through twenty-first derivations.** Repairs are
    logged in each derivation's `change_log.md`. Shared files touched:
    `ci/check_mutation_bite.py` (the eighteenth, twentieth and twenty-first
    panels gain or change bite cases for the repaired checks; the seventeenth
    to twenty-first panels are put in order, with the blank lines between
    them restored), `lean4/lakefile.toml` (a final newline), and `run_contract.md`
    (the eighteenth plan moved after the seventeenth's, where the merge had
    put it before). Nothing in `lean4/H3V7N5QF/` … `lean4/Seventeenth/`,
    `code/xry/` … `code/seventeenth/`, or `evidence/` through
    `evidence/seventeenth/` was modified.

39. **Whole-repo review citation detector (2026-09-23).** Findings F001–F010
    identified cited Lean names absent from ten derivations' own axiom
    reports. The shared `ci/check_axiom_citations.py` checks backticked
    theorem/lemma citations against each Lean-generated report. Its test
    removes and restores the second derivation's real `Reach.legal` report
    line, proving the missing-line defect fires. `ci/OEWAS_GATES.md` records
    the exact reach and limits. The individual `Axioms.lean`, regenerated
    report and manifest edits are logged in their derivations' change logs;
    no theorem statement or seed is changed.

40. **Fenced whole-repo review and proposal area (2026-09-23).** Added
    `meta/` for the 21-derivation audit, correspondence and Genesis
    comparisons, local receipts, and ten future seed proposals. Its
    categorical and biological vocabulary is outside the derivational seal:
    no `meta/` file is an input to a blind seed, paper, or theorem. Added
    ten digest entries to `ci/prose_watchlist.json` for that vocabulary
    and the external repository name, with deliberate pins for tracked
    review prose. The preexisting per-paper pins are checked unchanged by
    `meta/review/check_paper_pins.py`. The proposal changes themselves do
    not alter the repair branch's theorem, generator, or axiom-report files;
    this integration also carries the separately reviewed repair commit.
    `prompt/` remains untouched.

41. **Isolation restored for later derivations (2026-09-24).** Since
    2026-09-18 (commit `f255ba5`), `.claude/settings.json` allowed the web
    tools and outside servers and denied nothing, so the third through
    twenty-first derivations were isolated by instruction only. The deny
    list is restored (web fetch and search, `curl`, `git fetch`, `pull`,
    `push` and `remote`, `gh`, package installs, `lake update`, outside
    connectors and servers, edits to `.claude/`), and reads outside the
    working directory are blocked again. The review plan appended to
    `run_contract.md` for item 40 moved verbatim to
    `meta/review/plan_2026-09-23.md`, and the two closing design-note
    sections of `ci/OEWAS_GATES.md` moved verbatim to
    `meta/review/detector_design_notes.md`, so that no file a derivation
    loads or reads for its gates carries review or analogy vocabulary.
    `run_contract.md` gains a short operator note on isolation, the docstring of
    `ci/check_prose_watchlist.py` no longer names another repository, and a
    tracked `AGENTS.md` now only points to `run_contract.md` (an untracked stale
    copy of an older `run_contract.md` was removed from the main checkout). The
    watchlist pin is regenerated for these moves only; every per-paper pin
    is unchanged. The prompts of the sixteenth through twenty-first
    derivations also carry phrasing from outside this repository; `prompt/`
    is read-only, so they are left as they are and the finding is recorded
    in `meta/climbing/blindness.md`. Nothing under `prompt/`, `code/`,
    `lean4/`, `evidence/`, or any paper body changes.

42. **The twenty-second seed installed; the watchlist counts `prompt/`
    (2026-09-25).** By the author's rulings of 2026-09-25,
    `prompt/twentysecond/seed_prompt.md` (SHA-256
    `dd6ea130764ddc6336ba4e21adcac1493cfca11312574dabf25c9859cddefd04`) and
    `prompt/twentysecond/prompt.md` (SHA-256
    `a09505016125a4d53a653ebbfb53aef34cff86b846756f34b08e80197409fc3d`) are
    installed as LF bytes. The seed is the ninth seed
    (`7231e4280445abcc74f5fc22e5c741178cae507854d93af49878404fc1a9d135`)
    with one sentence replaced. `ci/check_prose_watchlist.py` no longer
    excludes `prompt/`: every prompt, the new one included, is counted
    under the pin. In a sparse checkout it sets aside the pins of files it
    does not hold, and it refuses to regenerate there.
    `ci/prose_watchlist.json` gains 16 watched digests, and the pin is
    regenerated. Tests in `tests/test_prose_watchlist.py` cover the new
    scope and the sparse case by injection. No earlier prompt, code, Lean,
    evidence, or paper file changes.

43. **The twenty-third seed installed; runs start from a clone
    (2026-09-26).** `prompt/twentythird/seed_prompt.md` (SHA-256
    `84eda21987126db16a43261ccc98d6fef23449c9c580a1bb5cf275b4f378578f`) and
    `prompt/twentythird/prompt.md` (SHA-256
    `b9d8c293dec647f6c03f7712e8253d0b8360379ff9585825bf00214f1388df8a`) are
    installed as LF bytes. The seed is the twenty-second seed
    (`dd6ea130764ddc6336ba4e21adcac1493cfca11312574dabf25c9859cddefd04`)
    with its sameness sentence extended and one sentence added. From this
    derivation on, a run starts in a clone of a one-commit snapshot of
    `main` that omits `meta/`, and the operator replays its commits onto
    `main`. `ci/check_prose_watchlist.py` therefore sets aside the pins
    under a tree that no tracked file lies in (`meta/`), and refuses to
    regenerate there; `tests/test_prose_watchlist.py` covers both sides by
    injection. `run_contract.md`'s operator note says the same. No earlier prompt,
    code, Lean, evidence, or paper file changes.

44. **The twenty-fourth and twenty-fifth seeds installed (2026-09-25).**
    `prompt/twentyfourth/seed_prompt.md` (SHA-256
    `ebbf2fb621125898aa28ef13f7c9a12f1ddac81f52b15d6ea4cf004e805cf89a`),
    `prompt/twentyfourth/prompt.md` (SHA-256
    `835a1074af291750c63ea95e014bc0b368e1d67a196318c1a5dc4474890f7ee5`),
    `prompt/twentyfifth/seed_prompt.md` (SHA-256
    `79a757575547a15ab29fce9d83efa081d04c75f76034ca15a5533449b324507b`) and
    `prompt/twentyfifth/prompt.md` (SHA-256
    `57dbecc1a88896072cfee9a2d98fb009cd3fe4fdfb0f31253cfd60579df7b3d5`) are
    installed as LF bytes. Each seed is the twenty-third seed
    (`84eda21987126db16a43261ccc98d6fef23449c9c580a1bb5cf275b4f378578f`)
    with one kind of change added to its list and one sentence added; the
    two seeds differ only in that kind and that sentence. The two
    derivations are siblings: each run starts from the same snapshot, and
    their commits land on one branch. No earlier prompt, code, Lean,
    evidence, or paper file changes.

```

## `atlas/archive/040_genesis_ongoing/paper/claim_ledger.md`

- original: `atlas/archive/040_genesis_ongoing/paper/claim_ledger.md`
- sha256: `34530ca3f714274f7f03a1cd5dffcdd1fb76e50ec20749a03a72956e5f93fd1c`
- words: 2377

```markdown
# Claim ledger

Status: **given**, **chosen**, **derived**, **computed**, **refuted**, **open**
(see `paper/paper.md`). Lean names are in namespace `Seed`, files under
`lean4/H3V7N5QF/`. Axiom report: `evidence/lean_axioms.txt`; "std" means the
theorem depends on `propext`, `Classical.choice`, `Quot.sound` only; "none"
means no axioms. No `sorry`, `admit`, or declared axiom occurs in `lean4/`
(scanned by `code/xry/leanreport.py`, recorded in the same file); the report
is refused if the build warns of `sorry` or a cited theorem depends on anything
outside the three axioms above.

## Given

| ID | Statement | Status | Evidence | Axioms | What would falsify it |
|---|---|---|---|---|---|
| G1–G14 | The fourteen sentences of the seed, as listed in `paper.md` §1 | given | `prompt/seed_prompt.md` | — | a sentence of the seed that says otherwise |

## Chosen

| ID | Statement | Status | Evidence | Axioms | What would falsify it |
|---|---|---|---|---|---|
| C1 | An assertion is asserted or not; no multiplicity | chosen | wording of the seed ("is asserted", "whether") | — | a seed sentence that uses multiplicity |
| C2 | To begin with there are exactly the terms `a`, `b` | chosen | the seed flags exactly `bra` as not given; harmless by D9 | — | a seed sentence naming another term to begin with |
| C3 | No cap on the number of terms | chosen | harmless for results and fewest changes by the remark in D8; not claimed for answers | — | a seed sentence giving an alphabet and one letter per term |
| C4 | Sameness under two readings, FREE and ANCHORED, both kept | chosen | `code/xry/state.py`; all evidence files exist for both | — | a proof from the seed that one reading is excluded |
| C5 | Adding what is asserted, removing what is not, identifying a term with itself are not changes; a new term has no assertion; an added assertion is between terms there | chosen | G6 ("exactly one of", "nothing else") | — | a seed sentence allowing a combined change |
| C6 | A result is a legal state up to sameness; one performed change counts one; refusals are attempts that change nothing; round `k` attempts the changes of the results first reached in round `k − 1`, each result's fewest additions first | chosen | `code/xry/explore.py` | — | — (a convention; D10 makes results independent of it) |
| C7 | The obstruction is the set of assertions that would become `xrx`; remove = remove them, then perform; build = additions reaching a legal state that gives the would-be outcome when the added terms are identified back, fewest additions first | chosen | `code/xry/changes.py` (`answers`, `is_build_of`); the readings dropped: D4, D5 | — | — (D10 makes results independent of it) |
| C8 | Bound: at most 5 terms (FREE), 4 terms (ANCHORED) | chosen | `evidence/summary.json` (`plan`) | — | — |
| C9 | `r` does not write a term | chosen | writing only | — | — |

## Derived

| ID | Statement | Status | Evidence | Axioms | What would falsify it |
|---|---|---|---|---|---|
| D1 | `a` and `b` are two terms | derived | Lean `given_distinct` | none | a legal asserting with `a = b` and `arb` |
| D2 | On the given terms exactly two legal states contain `arb`; they differ; each is one change from the other | derived + computed | Lean `two_states_on_given_terms`, `two_states_differ`, `givenA_to_givenB`, `givenB_to_givenA`; `evidence/given.json` (`count: 2`) | std; `two_states_differ`: `propext` | a third legal state on `a`, `b` with `arb` |
| D3 | Obstructed changes are exactly: adding `xrx`; identifying `u`, `v` with `urv` or `vru` asserted | derived + computed | Lean `identify_legal_iff`, `addAssertion_legal_iff`, `remove_legal`, `addTerm_legal`, `identification_obstructed_iff`, `image_loop_iff`; `tests/test_changes.py::test_obstructed_exactly_when_some_xrx_would_be_asserted` | std; `image_loop_iff`: none; `identification_obstructed_iff`: `propext` | a legal state and a change where the rule and the outcome disagree |
| D4 | Adding `xrx` is obstructed in every state | derived | Lean `adding_xrx_always_obstructed` | std | a state in which adding `xrx` leaves no `xrx` |
| D5 | An obstruction to identifying `u`, `v` is cleared only by removing `urv`, `vru`; once asserted, `xrx` survives replacements and additions | derived | Lean, for one change: `obstruction_persists`, `identify_keeps_apart`; for a sequence of changes: paper §4 (D5), not in Lean (O6); Lean `loop_survives_replacement`, `loop_survives_additions`, `only_removal_restores` | std; the two `loop_survives_*`: none | a performed change other than the removal after which `u`, `v` (or their replacements) are unrelated |
| D6 | Every result is legal, finite, and has at least one term | derived | Lean `Step.legal`, `Step.wf`, `Step.nonempty`, `Reach.legal`, `Reach.wf`, `Reach.nonempty`; finiteness: paper §4 | std | a sequence of changes ending with no term, or with `xrx` |
| D7 | (ANCHORED) Once `a`, `b` are one term they stay one term and `arb` is never asserted again | derived | Lean `Step.names_stay_merged`, `Reach.names_stay_merged`, `Reach.arb_gone_for_good` | std | a sequence of changes after which `a ≠ b` again |
| D8 | Fewest changes to a result = terms + assertions − size of what is given + 2 · destroyed givens | derived + computed | Lean `Step.costA_le`, `Step.costB_le`, `fewest_changes_lower_A`, `fewest_changes_lower_B`, `reach_by_edits`, `edits_count`, `givenA_to_oneTerm`, `givenB_to_oneTerm`, `fewest_changes_A`, `fewest_changes_B`; rewriting step and FREE closed form: paper §4; `evidence/results_*.csv` (columns `round_first_reached`, `fewest_changes_by_formula`), `evidence/summary.json` (`round_equals_cost_formula_for_every_result: true`, `free_cost_closed_form_checked_on: 476`, `free_cost_closed_form_mismatches: []`) | std | one explored result whose round differs from the formula; a Lean build failure |
| D9 | Every finite legal state with at least one term, names anywhere, is a result under either beginning | derived + computed | Lean `reach_by_edits`, `givenA_to_oneTerm`, `givenB_to_oneTerm` (names at `a = 0`, `b = 1` or `a = b = 0`); names elsewhere: rewriting step, paper §4 (D8), open in Lean (O3); `evidence/summary.json` (`explored_equals_independent_count: true`) | std | a legal state within the bound missing from `evidence/results_*.csv` |
| D10 | Every answer is a sequence of unobstructed changes; the results are those of unobstructed changes alone; removing first or last gives the same state | derived + computed | Lean `remove_obstruction_first_or_last`, `remove_answer_one_way`, `remove_answer_two_way` (only `vru` asserted: rewriting step, O3), `build_answer`, `build_answer_reverse`; `evidence/summary.json` (`answers_reaching_something_new: []`, for the answers within the bound; those beyond it belong to the frontier) | std | an answer within the bound whose result is unexplored or appears later than the state's round plus the answer's changes |
| D11 | Fewest-addition builds for `xrx` add one term and one assertion; identifying the term back gives the would-be outcome; no build does with less | derived + computed | Lean `build_gives_back`, `build_reverse_gives_back`, `build_needs_term_and_assertion` (a new assertion mentions a term outside the old terms; that this term belongs to the build is not in the Lean statement, which assumes no well-formedness of the build); `tests/test_changes.py::test_every_build_with_one_added_term` (one state, `d = 2`); `evidence/given.json` (`builds_answering_xrx_on_one_term`) | std | a build with no new term or no new assertion |
| D12 | Within the bound the exploration is complete, rounds equal fewest changes without bound, and the frontier is exact | derived + computed | paper §4 (D12); `evidence/summary.json`, `evidence/counts.csv`, `evidence/frontier_*.csv`, `frontier_entries_are_1_plus_2N_per_state_with_N_terms` | — | a mismatch between explored counts and `evidence/counts.csv`; a frontier state with other than `1 + N` leaving attempts or `1 + 2N` frontier entries |

## Computed

| ID | Statement | Status | Evidence | Axioms | What would falsify it |
|---|---|---|---|---|---|
| K1 | Legal states up to FREE sameness with 1–6 terms: 1, 3, 16, 218, 9 608, 1 540 944; never both ways: 1, 2, 7, 42, 582, 21 480; with names (ANCHORED): 1, 8, 100, 2 864, 224 904, 54 411 072 | computed | `evidence/counts.csv`, `evidence/summary.json`; cross-checked by listing for 1–3 terms (`tests/test_orbits.py`) and by the exploration for 1–5 / 1–4 terms | — | a regenerated file with another hash; a listing that disagrees |
| K2 | Results within the bound: 9 846 (FREE), 2 973 (ANCHORED); last round with a new result 22 / 21 (FREE without / with `bra`), 17 / 18 (ANCHORED) | computed | `evidence/rounds_*.csv`, `evidence/summary.json` | — | regeneration gives other numbers |
| K3 | New results per round without bound, rounds 0–20, all four combinations (e.g. round 20, ANCHORED without `bra`: 33 748 590 999) | computed from D8 | `evidence/rounds_*.csv` (last column); agreement with the exploration in rounds `0 … N − 2` (`rounds_agreeing_with_unbounded_formula`) | — | D8 false; or disagreement in an early round |
| K4 | Attempts and obstructed attempts within the bound: 351 130 / 121 792 (FREE), 67 222 / 24 859 (ANCHORED); frontier 9 608 states / 57 648 attempts / 105 688 entries (FREE) and 2 864 / 14 320 / 25 776 (ANCHORED) | computed | `evidence/rounds_*.csv`, `evidence/frontier_*.csv`, `evidence/summary.json` | — | regeneration gives other numbers |
| K5 | Results by terms and assertions added to what is given | computed | `evidence/added_*.csv`, `evidence/results_*.csv` | — | regeneration gives other numbers |
| K6 | Of the statements tested, only "no `xrx`" and "at least one term" hold in every result within the bound; each other statement has a result where it holds and one where it fails | computed | `evidence/follows_*.csv` | — | a listed witness that is not legal or not a result |
| K7 | Evidence is regenerable: a fresh run reproduces every computed file of `evidence/` byte for byte | computed | `python code/generate.py --check`; `tests/test_evidence.py::test_command_line` (the check itself, on a small plan); `evidence/MANIFEST.sha256` | — | `--check` reporting a difference |
| K8 | Tests: 92 passed; line coverage 100.00 %, branch coverage 99.35 % of `code/`; `mypy --strict` clean | computed | `python -m pytest`; `python code/xry/gate.py <coverage.json>`; `python -m mypy` | — | a failing run |

## Refuted

| ID | Statement refuted | Status | Evidence | Axioms | What would falsify the refutation |
|---|---|---|---|---|---|
| R1 | `a` and `b` are one term to begin with | refuted | D1 | none | a legal state asserting `arb` in which `a` and `b` are one term |
| R2 | Some answer makes adding `xrx` performable | refuted | D4 | std | a state in which adding `xrx` leaves no `xrx` |
| R3 | An obstructed identification can be cleared by building, without a removal | refuted | D5 (sequences: paper, not in Lean; O6) | std | a sequence of changes without a removal after which identifying the terms that `u`, `v` became is unobstructed |
| R4 | Some sequence of changes reaches a state without terms | refuted | D6 (`Reach.nonempty`) | std | a sequence of changes ending with no term |
| R5 | After `a`, `b` are identified, some changes tell them apart or assert `arb` again | refuted | D7 | std | a sequence of changes after which `a ≠ b`, or `arb` is asserted again |
| R6 | Some answer reaches a result that unobstructed changes do not reach | refuted | D10 | std | an answer whose result no sequence of unobstructed changes reaches |
| R7 | `bra` is asserted and asserting passes on from `xry`, `yrz` to `xrz` | refuted | Lean `passing_on_refutes_bra` | none | a legal state asserting `arb` and `bra` in which asserting passes on |

## Does not follow

| ID | Statement | Status | Evidence | Axioms | What would falsify it |
|---|---|---|---|---|---|
| N1 | `bra` is asserted | does not follow (derived) | Lean `bra_not_derived` | `propext` | a derivation of `bra` from G3, G4 |
| N2 | `bra` is not asserted | does not follow (derived) | Lean `bra_not_refuted` | none | a derivation of not-`bra` from G3, G4 |
| N3 | Never both ways; passing on; every term first; always both ways | do not follow (computed witnesses: the two beginnings) | `evidence/follows_anchored_*.csv` | — | one of the two beginnings being illegal |
| N4 | `arb` stays asserted; `a`, `b` stay two; exactly two terms; something asserted | do not follow for results (computed witnesses) | `evidence/follows_*.csv` (first rounds 1, 2, 1, 1 without `bra`; 1, 3, 1, 2 with it) | — | a listed witness not being a result |
| N5 | Any statement about the asserting that holds in one finite legal state and fails in another | does not follow (derived from D9) | D9 | std | D9 false |
| N6 | Which answer an obstructed change gets | does not follow (derived from D3, D4, D5, D10) | as cited | std | — |
| N7 | Growth: that terms must be added | does not follow (witnesses: what is given, which adds no term, and a result one change away that adds one); that every result is finite is derived (D6) | `evidence/added_*.csv` | — | what is given not being a result |

## Open

| ID | Statement | Status | Evidence | Axioms | What would settle it |
|---|---|---|---|---|---|
| O1 | The seed read with multiplicity of assertions | open | not explored | — | a model of states with multiplicity and its exploration |
| O2 | Number of new results in rounds 21–100 | open | determined by D8; not computed | — | a count up to sameness for up to 102 terms |
| O3 | Lean proof that changes commute with rewriting of terms (carries `fewest_changes_A/B` to every writing; used by D8, D9, D10) | open in Lean; proved on paper; computed within the bound | paper §4 (D8) | — | a Lean proof |
| O4 | Results beyond the declared bound, listed | open | frontier exported | — | a larger run |
| O5 | Other readings of "build structure" | open as to records; closed as to results (D10) | paper §3 (C7) | — | — |
| O6 | Lean proof of D5 for a sequence of changes (the Lean statements are for one change) | open in Lean; argued on paper (D5) | paper §4 (D5) | — | a Lean proof |

```

## `atlas/archive/040_genesis_ongoing/paper/paper.md`

- original: `atlas/archive/040_genesis_ongoing/paper/paper.md`
- sha256: `3a501e7b57db6b17f4db2555539334e7d267c473aa10f9a674350712ff3ea296`
- words: 5717

```markdown
# What follows from `arb`, no `xrx`, and four kinds of change

Input: `prompt/seed_prompt.md`. Task: `prompt/prompt.md`. Claim IDs refer to
`paper/claim_ledger.md`. Lean names refer to `lean4/H3V7N5QF/`; their axiom
report is `evidence/lean_axioms.txt`. Computed files are in `evidence/`, written
by `python code/generate.py`.

Every notion below carries one source status: **given** (said by the seed),
**chosen** (a reading fixed here where the seed is silent; the unchosen
readings are listed), **derived** (proved), **computed** (output of `code/`),
**refuted** (proved impossible), **open**.

## 0. Findings in brief

1. `a` and `b` are two terms (derived). Whether `bra` is asserted is
   independent of what is given (derived: two legal models). On the given terms
   there are exactly two legal states containing `arb`; both are kept as
   alternatives for what is given, and each is one change away from the other.
2. Exactly two kinds of change can be obstructed: adding `xrx`, and identifying
   `x` and `y` while `xry` or `yrx` is asserted (derived). The first is
   obstructed in every state and nothing can clear it. The second is cleared by
   removing the assertions between the two terms and by nothing else.
3. However obstructed changes are answered, the results are the same: every
   answer is a sequence of unobstructed changes (derived). The protocol of
   obstruction and answer adds records, not results.
4. The results are all finite legal states with at least one term — every one
   of them, and nothing else (derived). So a statement about the asserting
   holds in every result only if it holds in every finite legal state; nothing
   beyond "no `xrx`" is forced.
5. The fewest changes that reach a result is given by a closed formula (derived,
   Lean): *terms plus assertions of the result, minus terms plus assertions of
   what is given, plus two for each given that the result has destroyed.* A
   destroyed given is a given assertion no longer asserted between `a` and `b`,
   or the twoness of `a` and `b`.
6. Identifying `a` and `b` cannot be undone: no sequence of changes tells them
   apart again, and `arb` is then never asserted again (derived; meaningful only
   when the names `a`, `b` are kept).
7. 100 rounds cannot be listed: every round has new results, 33 748 590 999 of
   them in round 20 alone under one reading (computed from 5.). Declared bound:
   at most 5 terms (any rewriting) and 4 terms (names kept). Within the bound
   the exploration is complete, certified by an independent count, and the
   frontier is exported exactly.

## 1. What the seed gives

| ID | Given |
|---|---|
| G1 | Terms are written with letters. |
| G2 | An assertion is written `xry`, where `x` and `y` are terms. |
| G3 | `arb` is asserted. |
| G4 | For no term `x` may `xrx` be asserted. |
| G5 | Whether `bra` is asserted is not given. |
| G6 | A change is exactly one of: identifying two terms; removing an assertion; adding a term; adding an assertion. Nothing else is a change. |
| G7 | Identifying two terms replaces both by one term in every assertion. |
| G8 | A change that makes some `xrx` asserted is obstructed. |
| G9 | An obstructed change must be answered: remove the obstruction, or build structure by further changes; declare which; record the change, the obstruction, the answer. |
| G10 | A refused change is recorded and changes nothing. |
| G11 | Attempt every change, fewest additions first; for every result record how many terms and assertions it adds to what is given. |
| G12 | Two results that differ only in how their terms are written are the same result. |
| G13 | Attempt 100 changes along each alternative, earlier changes on every alternative before later ones; do not invent a change; if too many, declare a finite bound, export the exact frontier, prove what is complete within it. |
| G14 | Any outcome is valid. |

## 2. Notions and their sources

| Notion | Source | Note |
|---|---|---|
| term, letter, assertion `xry`, asserted | given (G1–G3) | |
| an assertion has a first and a second term | derived | the seed treats `arb` and `bra` as different (G3, G5) |
| asserted is yes/no, no multiplicity | chosen (C1) | unchosen: multiplicity; open O1 |
| legal state (no `xrx`) | given (G4) | a rule for every state ("may") |
| `a`, `b` are two terms | derived (D1) | |
| what is given has exactly the terms `a`, `b` | chosen (C2) | unchosen: more to begin with; shown harmless (D9) |
| two alternatives for what is given | derived (D2) | given C2 |
| supply of letters not capped | chosen (C3) | unchosen: a cap; harmless for results and fewest changes (D8 remark), not claimed for answers |
| `r` does not write a term | chosen (C9) | writing only |
| change, four kinds | given (G6, G7) | |
| non-changes; a new term has no assertion; an added assertion is between terms there | chosen (C5) | read off "exactly one of", "nothing else" |
| obstructed change | given (G8) | characterised: derived (D3) |
| the obstruction of a change | chosen (C7) | the assertions that would become `xrx` |
| refuse / remove the obstruction / build structure | given (G9, G10) | their exact content: chosen (C7); results independent of the choice: derived (D10) |
| result | chosen (C6) | a legal state up to sameness |
| sameness | given (G12) | two readings, both kept: chosen (C4) |
| terms and assertions added to what is given | given (G11) | counted against the terms `a`, `b` and the assertion `arb` for both beginnings, so the beginning with `bra` adds one assertion; may be negative. The fewest changes of D8 are counted from the beginning itself |
| round; what counts as one change | chosen (C6) | |
| bound, frontier | given (G13) | bound on terms: chosen (C8) |
| destroyed given, cost | derived (D8) | |
| counts of results | computed (K-claims) | |

## 3. Readings that had to be chosen

**C1. Asserted is yes or no.** The seed says "is asserted" of an assertion and
asks "whether `bra` is asserted". No sentence uses multiplicity. Unchosen: an
assertion may be asserted several times. Not explored (O1).

**C2. To begin with there are exactly the terms `a` and `b`.** Support: on
`a`, `b` the possible assertions are `ara`, `arb`, `bra`, `brb`; two are
forbidden, one is given, and the seed flags exactly the fourth as not given.
Unchosen: further terms or assertions to begin with. Every such beginning is a
legal state containing `arb`; by D9 it is a result of the chosen beginning,
reached by additions alone. So the unchosen reading moves the starting point and
adds no result.

**C3. No cap on the number of terms.** Not given either way. If at most `L ≥ 2`
terms can be written, every statement below about results and fewest changes
holds for states with at most `L` terms: the sequences of changes used in those
proofs never have more terms than their target, or two. Statements about
answers (the builds of D11, N6) are not claimed under a cap.

**C4. Sameness, two readings, both kept.** FREE: any rewriting of terms, `a`
and `b` included (the literal reading of G12). ANCHORED: rewritings that keep
the writing of `a` and `b` (because "what is given" names them and G11 compares
with it). Under ANCHORED a state remembers which terms carry the names; after an
identification one term may carry both. Under FREE, `arb` alone and `bra` alone
are the same result; under ANCHORED they are not. Nothing in the seed
eliminates either reading. All computations are done under both.

**C5. Non-changes.** Adding what is asserted, removing what is not, identifying
a term with itself: these change nothing, so by G6 they are not changes. A
change is exactly one of the four: a new term comes with no assertion, and an
added assertion is between terms already there.

**C6. Results and rounds.** A result is a legal state up to sameness. Round `k`
attempts every change on every result first reached in round `k − 1`, so each
change on each result is attempted once; attempting it again later would repeat
a known outcome. Within a result, changes are attempted fewest additions first,
and results are taken in a fixed order (unchosen: order all attempts of a round
by their additions; the results are the same). Each performed
change counts one; a refused change is an attempt of its round that changes
nothing; the further changes of an answer count one each. Unchosen: an
obstructed change and its answer count as one. By D10 the results are the same
under both; only round numbers move.

**C7. Obstruction and answers.** The obstruction of a change is the set of
assertions that would become some `xrx`: for identifying `x`, `y` those of
`xry`, `yrx` that are asserted; for adding `xrx` that assertion itself.
*Refuse*: recorded, nothing changes. *Remove the obstruction*: remove those
assertions, then perform the change. *Build structure*: by additions only, reach
a legal state from which identifying the added terms back gives exactly the
would-be outcome of the obstructed change; fewest additions first. For an
obstructed identification the state itself is such a build, with no addition
(the two terms stay two). For adding `xrx` the builds with fewest additions add
one term `t` and one assertion, `xrt` or `trx` (D11). Two other readings were
tried and dropped for cause (working notes in `research/reading_the_seed.md`,
not evidence): "perform, then
repair" cannot avoid a removal (D5), and "build until the change is
unobstructed" never succeeds (D4, D5). Under *any* reading in which further
changes are changes of the four kinds and no state holds `xrx`, the results are
the same set (D10). "Declare which" is read as: every answer is
recorded with its kind, and all three are kept as alternatives; no single answer
is declared for a change (N6: the seed does not fix one).

**C8. Bound.** At most 5 terms under FREE, 4 under ANCHORED: the largest that
complete in under a minute here (9 846 and 2 973 results).

**C9.** `r` writes assertions, not terms. Writing only.

## 4. What follows

Proofs are in Lean where a Lean name is given; otherwise the proof is here.

**D1. `a` and `b` are two terms.** If they were one, `arb` would be `xrx`.
Lean: `given_distinct`.

**D2. Exactly two beginnings.** On the terms `a`, `b` alone, a legal state that
contains `arb` either asserts `arb` only, or `arb` and `bra`; these differ.
Lean: `two_states_on_given_terms`, `two_states_differ`. Computed:
`evidence/given.json` (count 2). Each is one change from the other (add `bra`;
remove `bra`): `givenA_to_givenB`, `givenB_to_givenA`.

**D3. Which changes are obstructed.** In a legal state: identifying `u` and `v`
is obstructed exactly when `urv` or `vru` is asserted; adding `xry` is
obstructed exactly when `x` and `y` are one term; removing an assertion and
adding a term are never obstructed. Lean: `identify_legal_iff`,
`addAssertion_legal_iff`, `remove_legal`, `addTerm_legal`; for arbitrary (also
infinite) sets of terms `identification_obstructed_iff`, `image_loop_iff`.
Computed check on every change of all 69 legal states written on at most 3
terms: `tests/test_changes.py`.

**D4. Adding `xrx` is obstructed in every state.** No removal and no building
beforehand makes it unobstructed. Lean: `adding_xrx_always_obstructed`.

**D5. What clears an obstruction.** If `urv` is asserted then after any one
performed change either that change removed `urv`, or `urv` is still asserted,
or the change was an identification and the assertion between the replaced
terms is asserted; and a performed identification never merges the two terms of
an assertion. So identifying `u` and `v` stays obstructed until `urv` (and
`vru`) is removed. Lean, for one change: `obstruction_persists`,
`identify_keeps_apart`; the step from one change to a sequence of changes is the
"So" of this paragraph, not formalised (O6). And
once some `xrx` is asserted, every replacement of terms and every addition
leaves some `xrx` asserted; a legal state is reached again only by un-asserting
something: `loop_survives_replacement`, `loop_survives_additions`,
`only_removal_restores`.

**D6. What every result has.** Every result is legal, has at least one term,
and is finite. Lean: `Reach.legal`, `Reach.nonempty` (there is no change that
removes a term; an identification needs two). Finiteness: what is given is
finite and a change adds at most one term or one assertion; in Lean it is built
into the type of states.

**D7. An irreversible change (ANCHORED).** Once `a` and `b` are one term,
they are one term after every sequence of changes, and `arb` is never asserted
again. Lean: `Reach.names_stay_merged`, `Reach.arb_gone_for_good`. Under FREE
there are no names and every result is reachable from every result (remove
everything, identify down to one term, then D9).

**D8. Fewest changes (cost).** Let what is given have `m0` assertions (`1`
without `bra`, `2` with), so size `2 + m0`. For a legal state `G` with names let
`lost(G)` be the number of given assertions not asserted in `G` between the
terms named `a` and `b` if these are two terms, and `m0 + 1` if they are one
term. Then the fewest changes from what is given to `G` is

    terms(G) + assertions(G) − (2 + m0) + 2 · lost(G).

*Lower bound.* `size + 2·lost` rises by at most one per performed change:
adding raises size by one and loses nothing; a removal lowers size by one and
loses at most one given (one removal cannot be both `arb` and `bra`, since `a`
and `b` are two terms while either is asserted); an identification lowers size
by at least one and loses at most one given (it can merge `a` and `b` only when
nothing is asserted between them, by D3). A refused change changes nothing.
Lean: `Step.costA_le`, `Step.costB_le`, `fewest_changes_lower_A`,
`fewest_changes_lower_B`.
*Upper bound.* Remove the given assertions that `G` lacks; if `a` and `b` are
one term in `G`, identify them; add the missing terms; add the missing
assertions. Lean: `reach_by_edits`, `edits_count`, `givenA_to_oneTerm`,
`givenB_to_oneTerm`, and the two bounds together: `fewest_changes_A`,
`fewest_changes_B`.
*Scope of the Lean statement.* Lean speaks of written states and proves the
lower bound for every state reached, however written, and the upper bound for
states written with `a = 0`, `b = 1` (or `a = b = 0`). Two steps carry this to
results, which are states up to sameness; they are proved here, not in Lean
(O3). (1) Terms, assertions and destroyed givens are counted the same in every
writing, and every state with names has a writing with `a = 0`, `b = 1` or
`a = b = 0`. (2) A sequence of changes on results is a sequence of changes on
written states, because every change commutes with a one-to-one rewriting `π`:
adding the term `t` becomes adding `π(t)`; adding or removing `xry` becomes
adding or removing `π(x) r π(y)`; identifying `u`, `v` becomes identifying
`π(u)`, `π(v)`, since replacing after rewriting is rewriting after replacing;
"new", "asserted", "there" and "two terms" are kept because `π` is one-to-one;
and writing the one term of an identification as `v` instead of `u` is again a
rewriting. Under ANCHORED `π` keeps the names; under FREE the names are dropped
at the end.
*Under FREE* the names may be put anywhere, so the fewest changes is the least
value over all placements. In closed form `lost` becomes: `m0 + 1` for the
one-term state; `m0` if nothing is asserted; `1` if `bra` was asserted to begin
with and the state never asserts both `xry` and `yrx`; `0` otherwise. Computed:
closed form equals best placement on all 476 checks
(`evidence/summary.json`: `free_cost_closed_form_mismatches` is empty), and the
round of first appearance equals the formula
for every explored result under all four combinations (0 mismatches among
9 846 + 9 846 + 2 973 + 2 973).
*Remark (cap on terms).* The sequence of the upper bound never has more terms
than `max(2, terms(G))`. So a cap on the number of terms, and the declared
bound of the exploration, do not change fewest changes.

**D9. Everything legal is a result.** Every finite legal state with at least
one term, with the names on any terms, is a result under either beginning.
Lean: `reach_by_edits` (from any state to any legal state on at least the same
terms with the names in place), with `givenA_to_oneTerm`, `givenB_to_oneTerm`
for the case where `a` and `b` are one term. Lean places the names at `a = 0`,
`b = 1` (or `a = b = 0`); names elsewhere use the rewriting step of D8 (Scope),
proved here and not in Lean (O3).

**D10. Answers reach nothing new.** Removing the obstruction of an
identification is two or three performed changes (`remove_answer_one_way`,
`remove_answer_two_way`; where only `vru` is asserted, by writing `u` and `v`
the other way round, the rewriting step of D8, O3), and removing first or removing the resulting `xrx`
last gives the same state (`remove_obstruction_first_or_last`). A build is
performed additions (`build_answer`, `build_answer_reverse`). Refusal changes
nothing. Hence every answer is a sequence of unobstructed changes, and the set
of results is the set reached by unobstructed changes alone, under any reading
of G9 in which further changes are changes of the four kinds. Computed: for all
24 859 (ANCHORED) and 121 792 (FREE) obstructed attempts within the bound, every
answer whose result is within the bound (51 665 and 269 296 answers) reaches an
explored result, no later than the round of the state plus the changes the
answer performs (`answers_reaching_something_new` is empty in
`evidence/summary.json`). The answers whose result leaves the bound (22 912 and
96 080) belong to the frontier and are not checked.

**D11. Builds.** For an obstructed `xrx` on a state that has `x` and lacks `t`:
adding `t` and `xrt` (or `trx`) and then identifying `t` with `x` gives exactly
the would-be outcome of adding `xrx` (`build_gives_back`,
`build_reverse_gives_back`). No build does with less: a legal state whose terms,
replaced by a map that keeps the old terms, give `xrx`, asserts something new
that mentions a term outside the old terms (`build_needs_term_and_assertion`).
The Lean statement does not assume that the build is well formed, so it does
not show by itself that this term is a term of the build. `one_term_builds`
lists `3 · 2^d` builds with one added term for a state in which `x` occurs in
`d` assertions; `tests/test_changes.py` checks this on one state (`d = 2`) and
does not check that the list is complete. Remark (computed, FREE only): the one-term state,
asked to add `ara`, has three such builds; up to sameness they are exactly the
two alternatives for what is given (`evidence/given.json`).

**D12. Completeness within the bound.** Let `N` be the bound on terms.
(i) The exploration's results are exactly the legal states with at most `N`
terms. Every explored state is one by construction. Conversely the sequence of
D8's upper bound stays within `max(2, terms) ≤ N` terms; the exploration applies
every change to every result it finds and drops only outcomes with more than `N`
terms; so by induction along that sequence every such state is found.
Certificate (computed, independent method): for every number of terms and
assertions the number of explored results equals the number of legal states
obtained by counting states up to sameness directly (`code/xry/orbits.py`;
`explored_equals_independent_count`).
(ii) The round in which a result first appears within the bound is its fewest
changes without any bound: not less, since sequences within the bound are
sequences; not more, by the remark in D8.
(iii) The frontier is exact: only adding a term raises the number of terms, so
the attempts that leave the bound are, for each result with `N` terms, "add a
term" and its `N` obstructed `xrx`, each of which leaves by both of its
fewest-addition builds: `1 + N` attempts and `1 + 2N` frontier entries per such
result. Computed (`frontier_entries_are_1_plus_2N_per_state_with_N_terms` in
`evidence/summary.json`; `evidence/frontier_*.csv`).

## 5. What does not follow

Each item has two legal witnesses, or a proof.

**N1. `bra`. N2. Not `bra`.** Both beginnings are legal and contain what is
given. Lean: `bra_not_refuted`, `bra_not_derived`.

**N3. Anything on which the two beginnings differ.** "Never both `xry` and
`yrx`": holds without `bra`, fails with it. "Whenever `xry` and `yrz` then
`xrz`": holds without `bra` (vacuously), fails with it (`arb`, `bra`, no `ara`).
"Every term is first in some assertion": fails without `bra`, holds with it.
"Whenever `xry` then `yrx`": fails without, holds with.
(`evidence/follows_anchored_*.csv`, column `in_what_is_given`.)
Note the conditional fact, which is derived but whose premise is not given: if
asserting passed on from `xry`, `yrz` to `xrz`, then `bra` would be refuted
(`passing_on_refutes_bra`). Since passing on is not given, nothing follows.

**N4. That what is given survives.** `arb` stays asserted: fails after one
change. `a` and `b` stay two: fails after two changes without `bra`, three with
it. Exactly two terms: fails after one. Something is asserted: fails after one
change without `bra`, two with it. (`evidence/follows_*.csv`: first rounds
1, 2, 1, 1 without `bra` and 1, 3, 1, 2 with it; the first two statements are
about the names, so only the ANCHORED files have them.)

**N5. Anything about the asserting that is not true of every finite legal
state.** By D9 every finite legal state with at least one term is a result. So a
statement about which assertions are asserted that holds in one such state and
fails in another does not follow. Of the
thirteen statements tested, exactly "no `xrx`" and "at least one term" held in
every result within the bound (`statements_holding_in_every_result`); both are
proved for all results (D6).

**N6. Which answer an obstructed change gets.** Refusal is always possible;
removal is possible exactly for identifications (D4, D5); a build is always
possible (adding a term is never obstructed, D3). No result needs a build, and
no result needs an obstructed change to be attempted at all (D10). The seed's
"must be answered" does not determine the answer.

**N7. Growth.** Nothing forces terms to be added: what is given adds no term,
and one change gives a result that adds one (§6). That every result is finite is
derived (D6); whether terms can be added without end is not given (C3).

**Refuted** (each a proved impossibility): `a` and `b` one term to begin with
(R1, D1); an answer that makes adding `xrx` performable (R2, D4); clearing an
obstructed identification by building, without a removal (R3, D5); a state
without terms (R4, D6); telling `a` and `b` apart again, or asserting `arb`
again, after identifying them (R5, D7); an answer that reaches a result
unobstructed changes do not reach (R6, D10); `bra` together with passing on (R7).

## 6. The exploration

**Protocol.** From each beginning, under each reading of sameness (four runs):
round by round, every change on every result first reached in the round before
(C6), each result's changes fewest additions first (identifications and removals
add nothing; then adding a term; then adding an assertion — the seed's order).
All three dispositions of an obstructed change are kept as alternatives. For
every attempt within the bound of 3 terms the change, the obstruction and every
answer are recorded: `evidence/attempts_bound3_*.jsonl` (228 and 1 350
attempts). Within the declared bounds attempts are counted and their answers
checked (D10), not recorded one by one. In the logs `beyond_bound` marks an
attempt whose own outcome has more terms than the bound; each answer records its
result, whose key begins with its number of terms. Attempts on what is given:
`evidence/given.json`.

**The six attempts on what is given, without `bra`** (names kept):

| change | adds | obstruction | outcome or answers |
|---|---|---|---|
| identify `a` and `b` | 0, 0 | `arb` | refused: nothing changes · remove the obstruction: remove `arb`, then identify → one term, nothing asserted (−1, −1) · build: the state itself |
| remove `arb` | 0, 0 | — | `a b`; nothing asserted (0, −1) |
| add a term | 1, 0 | — | `a b c`; `arb` (1, 0) |
| add `ara` | 0, 1 | `ara` | refused · remove the obstruction: impossible under C7 (D4) · build: add `c`, add `arc` (1, 1); or add `c`, add `cra` (1, 1) |
| add `bra` | 0, 1 | — | the other beginning (0, 1) |
| add `brb` | 0, 1 | `brb` | refused · impossible · build: add `c`, add `brc`; or add `c`, add `crb` |

With `bra` the list is: identify (obstructed by `arb` and `bra`; removal takes
two removals), remove `arb`, remove `bra`, add a term, add `ara`, add `brb`
(both obstructed).

**Results by what they add to what is given** (ANCHORED, without `bra`, bound 4;
all rows in `evidence/added_*.csv`). A negative number means fewer than given.

| terms added | assertions added | results | first round | last round |
|---|---|---|---|---|
| −1 | −1 | 1 | 2 | 2 |
| 0 | −1 | 2 | 1 | 3 |
| 0 | 0 | 4 | 0 | 4 |
| 0 | 1 | 2 | 1 | 5 |
| 1 | −1 | 2 | 2 | 4 |
| 1 | 0 | 9 | 1 | 5 |
| 1 | 1 | 24 | 2 | 6 |
| 2 | −1 | 2 | 3 | 5 |
| 2 | 0 | 10 | 2 | 6 |
| 1 | 2 | 30 | 3 | 7 |
| 2 | 1 | 50 | 3 | 7 |

Results with the same additions appear in different rounds because of destroyed
givens: `a b; bra` adds (0, 0) like what is given, and needs two changes.

**Rounds.** New results per round within the bound, and without any bound (the
latter from D8 by counting states up to sameness, exact, to round 20;
`evidence/rounds_*.csv`):

| round | FREE, no `bra`: bound 5 / no bound | FREE, `bra`: bound 5 / no bound | ANCHORED, no `bra`: bound 4 / no bound | ANCHORED, `bra`: bound 4 / no bound |
|---|---|---|---|---|
| 0 | 1 / 1 | 1 / 1 | 1 / 1 | 1 / 1 |
| 1 | 3 / 3 | 2 / 2 | 3 / 3 | 3 / 3 |
| 2 | 7 / 7 | 5 / 5 | 9 / 9 | 8 / 8 |
| 3 | 11 / 11 | 14 / 14 | 23 / 24 | 23 / 24 |
| 4 | 23 / 24 | 27 / 28 | 59 / 67 | 57 / 65 |
| 5 | 44 / 51 | 64 / 69 | 135 / 186 | 133 / 184 |
| 10 | 1 168 / 6 512 | 1 589 / 12 986 | 398 / 52 823 | 348 / 52 520 |
| 20 | 5 / 2 007 940 774 | 1 / 6 545 687 688 | 0 / 33 748 590 999 | 0 / 33 697 933 916 |
| last round with a new result within the bound | 22 | 21 | 17 | 18 |
| rounds after that, to 100 | none new | none new | none new | none new |

Rounds `0 … N − 2` within the bound `N` agree with the counts without bound
(a result of round `k` has at most `k + 2` terms); later rounds are complete for
the states within the bound and blind beyond it. No change was invented: after
the last round with a new result, every attempt on every known result repeats a
known result or leaves the bound. Without a bound every round has a new result
(what is given plus `k` new terms costs `k`), so 100 rounds cannot be listed;
the set of results of round `k` is nevertheless determined for every `k` by D8
— membership is a formula — and only its size beyond round 20 is left open (O2).

**Totals.** Results within the bound: 9 846 (FREE; 1, 3, 16, 218, 9 608 by
number of terms) and 2 973 (ANCHORED; 1, 8, 100, 2 864). Changes attempted on
them: 351 130 and 67 222, of which obstructed 121 792 and 24 859. Results with at
least two terms in which every identification is obstructed: 633 and 564; what is given is one of
them under either beginning.

**Frontier.** Every result with `N` terms, each with `1 + N` attempts leaving
the bound and `1 + 2N` frontier entries (one for adding a term, one per build):
9 608 results, 57 648 attempts and 105 688 entries (FREE); 2 864, 14 320 and
25 776 (ANCHORED). `evidence/frontier_*.csv`, `evidence/summary.json`.

**Reproducibility.** `python code/generate.py` rewrites every computed file;
`evidence/MANIFEST.sha256` lists their hashes; `python code/generate.py --check`
regenerates into a temporary folder and compares every computed file with
`evidence/`, in both directions. `python code/lean_report.py` rebuilds `lean4/`
and rewrites `evidence/lean_axioms.txt`; it refuses to write it if the build
warns of `sorry` or a cited theorem depends on an axiom other than `propext`,
`Classical.choice`, `Quot.sound`. Tests: 92 passed; line coverage 100.00 %,
branch coverage 99.35 % of `code/` (`python code/xry/gate.py coverage.json`,
which `pytest` writes); `mypy --strict` clean.

## 7. Alternatives: kept, or eliminated by proof

| Alternative | Status |
|---|---|
| `bra` asserted / not asserted to begin with | both kept (N1, N2); all runs done for both |
| FREE / ANCHORED sameness | both kept (C4); all runs done for both |
| `a`, `b` one term to begin with | eliminated (D1) |
| a third legal beginning on the given terms | eliminated (D2) |
| more terms or assertions to begin with | kept as results of the chosen beginning (D9) |
| refuse / remove / build for each obstructed change | all kept in the records; as results they coincide with unobstructed changes (D10) |
| "remove the obstruction" for adding `xrx` | eliminated under the reading of C7 (D4) |
| builds with more than one added term or assertion | kept as results (they are legal states, D9); not listed as answers beyond the fewest (C7) |
| every legal state within the bound, up to sameness | kept; none dropped (D12) |
| counting an answered change as one | not computed; same results (D10), rounds differ |
| assertions with multiplicity | neither computed nor eliminated: open (O1) |

## 8. Open

- O1. Assertions with multiplicity (C1 unchosen).
- O2. The number of results of rounds 21–100 (finite and determined by D8).
- O3. Lean: the two steps from written states to results (D8, "Scope"): counts
  do not depend on the writing, and changes commute with one-to-one rewriting.
  Proved on paper, checked by computation within the bound, not formalised.
  Used by D8, D9, and the case of D10 in which only `vru` is asserted.
- O4. Listing results beyond the declared bound (the frontier says where to
  continue).
- O5. Readings of "build structure" other than C7: by D10 they cannot change
  the results; they could change which records count as answers.
- O6. Lean: D5 for a sequence of changes. The Lean statements are for one
  change; the step to sequences is the argument of D5, not formalised.

## 9. Nearest known results, and how the findings differ

References are from memory; no network was used, so they are unchecked.

- **Finite irreflexive relations, that is, loopless directed graphs.** A state
  is one; D9 says the process generates all of them. Their numbers up to
  isomorphism (1, 3, 16, 218, 9 608, 1 540 944 for 1–6 points) and those of
  oriented graphs (1, 2, 7, 42, 582, 21 480) are classical (Harary and Palmer,
  *Graphical Enumeration*; Pólya counting / the Cauchy–Frobenius lemma), and the
  computed counts reproduce them. Different here: the counts with two named
  points (1, 8, 100, 2 864, 224 904, 54 411 072), split by how the named points
  stand to each other, and the counts by cost (section 6).
- **Graph edit distance** (for instance Sanfeliu and Fu, 1983). Fewest changes
  is an edit distance, with two differences: there is no deletion of a point,
  only identification of two non-adjacent points, and the distance is from one
  fixed small graph. For that case D8 gives a closed form, which general edit
  distance does not have. The form "size difference plus twice the destroyed
  givens" and its proof by a potential that rises by at most one per step is the
  standard potential-function method; the statement itself was not found in
  memory as a known result.
- **Identification of non-adjacent vertices; homomorphisms; colourings.**
  Identifying two terms with nothing asserted between them is the elementary
  homomorphism of graph theory. Following identifications alone, the fewest and
  most terms one can end with are the chromatic and the achromatic number of
  the underlying graph (Harary and Hedetniemi); a side computation in
  `research/notes.md` (not evidence) agrees on 238 states. The seed's process differs by allowing removals and additions,
  which is why every state is reachable and no such invariant survives.
- **Irreflexive plus transitive gives asymmetric** (strict partial orders).
  `passing_on_refutes_bra` is this textbook fact. The seed does not give
  transitivity, and the finding is that `bra` is independent.
- **Independence by exhibiting two models** is the standard method of model
  theory; N1–N5 use nothing more.
- **Loops and their unfoldings.** Replacing a forbidden `xrx` by a new term `t`
  with `xrt` is the smallest case of unfolding a loop (covering constructions,
  the path and the two-cycle over a single loop). D11 is that remark with a
  minimality proof; the observation that what is given is itself such an
  unfolding of a one-term `xrx` is elementary and is only recorded.

What appears to be specific to this seed: the protocol of obstruction and
answer is conservative (D10); the cost of a result counts each destroyed given
twice (D8); and with names kept, the identification of the two given terms
cannot be undone (D7).

```
