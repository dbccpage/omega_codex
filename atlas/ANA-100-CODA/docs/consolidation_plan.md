# Plan: one CODA package in `atlas/ANA-100-CODA` (for Muse)

**AuthorityEffect:** None. This is a plan. Nothing has been merged yet.

## End state

`atlas/ANA-100-CODA` holds everything, and `ANA-101` to `ANA-110` are gone:

| One of each | Path |
| --- | --- |
| Paper | `paper.md` |
| Claim ledger | `paper_claim_ledger.md` |
| Change log | `paper_change_log.md` |
| Lean file set | `lean4/` (one Lake package, `Coda/<Part>/*.lean`) |
| Code folder | `code/` (`<part>/`, `shared/`, `tests/<part>/`) |

Parts, in merge order: `prim` (110), `foc` (108), `fda` (107), `mur` (106), `or` (105),
`cs` (104), `csq` (103), `q` (102), `a` (101), `gtla` (109). This follows the layer
numbers of the `images/detail_*` figures in ANA-100, with the primitives first and
GTLA last.

## What is there now (sampled on main at `41809f6f4b`, 2027-01-01)

Tests were run per folder with `pytest` after installing `sympy matplotlib nbformat scipy hypothesis pyyaml`.

| Folder | Passed | Failed or error | Note |
| --- | --- | --- | --- |
| 100 | 111 | 33 failed, 4 errors | mostly missing files |
| 101 | 90 | 1 failed | |
| 102 | 35 | 0 | |
| 103 | 102 | 1 failed | |
| 104 | 53 | 0 | |
| 105 | 0 | collection error | needs `fitz` (PyMuPDF) |
| 106 | 89 | 5 failed | some missing files |
| 107 | 107 | 0 | |
| 108 | 51 | 0 | |
| 109 | 178 | 1 failed | |
| 110 | 81 | 0 | |

- **Lean does not build as it stands.** No CODA folder has a lakefile. Most `.lean`
  files are several modules pasted together, with `import` lines in the middle, naming
  modules (for example `D01D02Records`) that are not in the tree. This was read from
  the files; `lake` was not run.
- ANA-110's Lean is outside the folder: `fm/lean/Aleph/Core/8.1.CodaPrimitiveAxiomatics.lean`,
  listed in `fm/lean/lakefile.toml`.
- `cochain_presentation.py` has 7 copies in 6 versions. `deposit_paths.py` has 9 copies
  in 3 versions. `generate_figures.py` has 10 different files under one name.
- About 235 claim IDs, not counting ANA-110, whose ledger uses another format.
  11 IDs appear in two ledgers: `FDN-01..03`, `CD-12` (100, 109), `BRIDGE-001..005`
  (103, 104), `OR-T4`, `OR-T9` (105, 109).
- `paper.md` in 100 is an 823-line overview. ANA-110's paper alone is 1,847 lines.
- Some tests write `public_export/` into their folder.

## Roles

Every role is a **fresh session**. No session grades its own work.

| Role | Does | May write | Never |
| --- | --- | --- | --- |
| Orchestrator (Arlo) | Writes `tasks.json`, builds packets, runs `gate.py`, commits on pass, keeps the receipt | task file, local commits | edits merged content itself; pushes |
| Builder | Moves one part of one thing into ANA-100 | the task's `allow` paths | changes a statement or a claim status |
| Tester | Writes tests that can fail for what the builder moved | `code/tests/<part>/` | weakens or deletes a test |
| Adversary | Compares source with merged: lost text, weaker statements, claim without Lean or code | `docs/consolidation/findings/<part>.md` | fixes what it finds |
| Falsifier | Gets only a claim row and its statement, and tries to break it: counterexample, dropped hypothesis, mutation | findings file, `code/tests/<part>/test_falsify_*.py` | sees the builder's notes |

A falsifier verdict is `BROKEN` (with a witness that replays), `SURVIVED` (with what
was tried) or `NOT_TESTED` (with why). `SURVIVED` is not proof. A `BROKEN` claim is
downgraded in the ledger by a separate builder task and noted in the change log.

## Rules for every task

1. **Copy, never move or delete.** `gate.py` fails any deletion. Sources stay untouched
   until the last step, which a person does.
2. **Copy by script, not by retyping.** `cp` or a short concatenation script, then small
   edits. This saves tokens and stops silent rewrites.
3. **Claim IDs, Lean declaration names and statuses do not change.** New prose says
   "terms" where it would have said "admission" (`CLAUDE.md`); existing names stay.
4. Keep the layer names fixed by `RULE_CODA_NOMENCLATURE_CANONICAL_001`. For example,
   CODA-Q is "the continuum", never "quantum".
5. Do not touch `dag/v2/`. Do not copy from outside the repo or from `src/_archive*`.
6. Each check is `python3 -I atlas/ANA-100-CODA/code/consolidation/check.py <what> <part>`
   plus, where named, `pytest` or `lake build`.
7. A blocked session replies `MUSE-KIT-BLOCKED: <what>` and changes nothing.

## Steps

Paths below are relative to `atlas/ANA-100-CODA/` unless they start with `atlas/` or `fm/`.
Task files must give full repo paths in `allow`.

### Step 0. Build the checks first (4 tasks)

| Task | Role | Goal | Done when |
| --- | --- | --- | --- |
| C0-1 | Builder | `code/consolidation/freeze.py` writes `docs/consolidation/baseline.json`: sha256 of every source file, every Lean declaration header, every claim row with ID and status, test counts | script reruns with no diff |
| C0-2 | Builder | `check.py` with `code`, `lean`, `claims`, `paper`, `links` against the baseline | each subcommand exits non-zero on the unmerged tree |
| C0-3 | Adversary | Tests that drop a claim row, weaken a Lean header, delete a paragraph and remove a test, and expect `check.py` to fail each | all four caught |
| C0-4 | Builder | Ignore `public_export/`; list test dependencies in `code/requirements-test.txt` | running all tests leaves `git status` clean |

After C0, `check.py` and the baseline appear in no task's `allow`, so the gate
protects them.

### Step 1. Code (13 tasks)

| Task | Goal | Done when |
| --- | --- | --- |
| C1-shared-1 | One `code/shared/cochain_presentation.py` from the 6 versions. A tester session first writes tests that run each old version on the same inputs and record where they differ | every old behaviour is kept or listed as a difference |
| C1-shared-2 | One `code/shared/deposit_paths.py` | tests of all three versions pass |
| C1-100 | Repair or explicitly list the 37 failing ANA-100 tests before anything lands on top | `check.py code base`; failures match a written list |
| C1-`<part>` (10) | Copy that part's code and tests into `code/<part>/` and `code/tests/<part>/`; point imports at `shared/` | passes at least the baseline count; no test removed |

Keep one `generate_figures.py` per part. Unique test file names, or package folders,
so that `pytest code/tests` collects all parts at once.

### Step 2. Lean (12 tasks)

| Task | Goal | Done when |
| --- | --- | --- |
| C2-0 | Lake package in `lean4/` on the toolchain in `fm/lean/lean-toolchain`, with Mathlib | `lake build` passes on an empty root |
| C2-`<part>` (10) | Look in full git history for the original modules. If found, restore them; if not, split the pasted file at its module boundaries into `lean4/Coda/<Part>/`. Record which was done | `lake build Coda.<Part>` and `check.py lean <part>`: every baseline header is present |
| C2-axioms | `#print axioms` for every ledger-named declaration into `lean4/axiom_report.txt` | no `sorryAx`; other axioms listed |

Known gate trip: the word `sorry` sits inside a block comment in `CODAGTLA.lean:42`
and `CODACSQ.lean:99`. The gate reads it as code, so reword the comment in the copy.

A declaration that does not compile is not patched to fit. The task reports blocked
and its claim is marked as not replayed.

### Step 3. One claim ledger (10 tasks, then falsify)

For each part, in merge order:

| Task | Role | Goal |
| --- | --- | --- |
| C3-`<part>` | Builder | Add the part's rows to `paper_claim_ledger.md`, original ID and status, with the new Lean and code paths. Update `claim_index.json` |
| F-`<part>` | Falsifier | Try to break every `PROVED` and computed claim of the part |
| A-`<part>` | Adversary | Is each Lean statement as strong as the sentence? Is any source claim missing? |

For the 11 shared IDs: if the two statements are the same, keep one row naming both
sources. If not, keep two rows with a source suffix (`OR-T4@109`) and say why.

### Step 4. One paper (one task per chapter, then review)

Outline: the current ANA-100 sections 1 to 3 as the frame, then one chapter per part,
then typed residuals, limits and references. Chapters keep the source definitions,
statements and proofs in full; only repeated background is merged.

| Task | Goal | Done when |
| --- | --- | --- |
| C4-0 | Outline with the source section that fills each heading; script that assembles the draft | every source heading is mapped or listed as dropped, with a reason |
| C4-`<chapter>` | Fill and join one chapter. Split ANA-110 into 3 or more tasks | `check.py paper <part>`: every claim ID and theorem block present |
| C4-review | Adversary reads the joined paper for contradictions, changed notation and claims stronger than the ledger | findings file; each item gets a task or a written refusal |

Figures and references move with their chapter (`check.py links`). The ANA-104 PDF
is a third-party paper: cite it by arXiv number 1001.2933 instead of copying it.

### Step 5. One change log (1 task)

C5: add a consolidation entry to `paper_change_log.md`, then append each child log
verbatim under its old folder name. Done when every source line is present.

### Step 6. Update `000-ATLAS-DAG` (2 tasks)

| Task | Goal |
| --- | --- |
| C6-1 | `atlas/000-ATLAS-DAG/coda_consolidation.tsv`: old path, new path, sha256, for every source file |
| C6-2 | Entry in `atlas_change_log.md` and a short paragraph in `README.md` pointing at the one CODA package and the table |

Do not hand-edit `atlas_claim_map.yaml` or `derivation_files.tsv`: they are generated.
Rebuild them after step 7 with the command in the ATLAS-DAG README. No `dag/v2` file
names an `ANA-1xx-CODA` folder.

### Step 7. Retire the old folders (a person does this)

1. Run the whole check from a fresh checkout: `check.py all`, `pytest code/tests`, `lake build`.
2. Point live references at the new paths: `atlas/000-ANOMALON/levels/level_08_*` and
   `level_09_*`, `atlas/ANA-003-WOLAND/paper_foundation.md`,
   `atlas/ANA-320-FSP/docs/meron_spacetime_series/meron_coda_continuum_bridge.md`,
   `atlas/llms.txt`. Leave historical records (archives, receipts, PMO tables) as written.
3. Remove `ANA-101` to `ANA-110`, and the ANA-110 file and lakefile line in `fm/lean`,
   in one PR. Git history keeps them.

## Running it

- One task, one fresh session, through `_kits/muse` (PR #1953). Mode A: tell Arlo
  "run C0-1 through the Muse kit". Mode B: `python3 _kits/muse/run.py tasks.json`.
- Write `tasks.json` one step at a time, after the previous step's findings are read.
- Example:

```json
[{"id": "C0-1",
  "goal": "Write freeze.py and the baseline as in step 0 of atlas/ANA-100-CODA/docs/consolidation_plan.md",
  "allow": ["atlas/ANA-100-CODA/code/consolidation", "atlas/ANA-100-CODA/docs/consolidation"],
  "check": "python3 -I atlas/ANA-100-CODA/code/consolidation/freeze.py --check"}]
```

- Stop for a person after steps 0, 2 and 4, and whenever a claim is `BROKEN`.
- The kit has not been tried with a real Meta model or on Windows. Treat C0-1 as that trial.

## Choices to change if you disagree

| Choice | Default in this plan |
| --- | --- |
| Paper length | Full chapters, every claim and proof kept |
| ANA-110 Lean | Comes back from `fm/lean` into the one Lean set |
| Old folders | Removed in step 7, no archive copy |
