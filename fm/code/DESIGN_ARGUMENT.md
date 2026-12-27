# fm/code design argument and refactor record (2026-12-26)

AuthorityEffect: None.

Four of the repository's own skills were run as opposed reviewers over
this directory, per Jeremy's commission; the fifth
(`techne-code-soviet-inspector`) inspected afterwards and its report is
`SOVIET_INSPECTION.md`. The reviewers genuinely disagreed. The
disagreements and the adjudication of each are recorded here; a
consensus list would have hidden exactly the decisions that matter.

Reviewers: `techne-code-principal-architect` (structure/boundaries),
`governance-clean-arch` + `bounded_contexts.yaml` (bounded contexts,
inward dependencies, single-root, no shims), `techne-code-python-anti-patterns`
(concrete smells, AP_PY_001–008), `techne-code-python-code-reviewer`
(contracts, callers, tests; minimal diff).

## The census they argued over

17 top-level scripts + `priced_features/benchmark.py` + 7 test files +
`pytest.ini` (30 files, 6,104 Python lines). One monolith:
`audit_lean_sources.py`, 1,446 lines / 78,051 bytes — 37% of the tree's
lines — with ~25 top-level functions spanning at least three
responsibilities (lake/source layout, checkpoint/spine verification,
source custody/MUB maps). One genuine kernel pair:
`finite_report_ir.py` (domain: normalize/replay) ← `finite_report_codec.py`
(boundary encoding), both consumed by `benchmark_finite_reports.py` and
`check_task_bound_replays.py`. Six `check_*.py` entry points, each with
its own CLI and exit codes.

## Disagreements and adjudications

### D1 — Split `audit_lean_sources.py` now, along its bounded contexts?

- **Principal-architect:** Yes. Three contexts are visible in the
  function list (lake layout: `lake_sources`, `lake_glob_matches`,
  `lake_builds_module`, `module_name`, `scoped_sources`; spine/checkpoint
  verification: `check_lake_roots`, `check_scoped_build`,
  `check_declaration_view`, `check_research_spine`; custody:
  `check_mub_source_map`, `check_nested_sources`, `verify_upstream`).
  A 1,446-line module is a God Aggregate; the dependency rule wants the
  layout kernel below the checkers that use it.
- **Governance-clean-arch:** Agrees the contexts are real, objects that
  a package inside flat `fm/code` invents a second root convention the
  bounded-context roster does not name, and `RULE_CLEAN_ARCH_NO_SHIMS_001`
  forbids leaving `audit_lean_sources` as a re-export of the pieces.
- **Anti-patterns:** Strongest yes. The monolith is the directory's
  AP_PY_006 (arrow/complexity) smell at file scale; size alone is the
  finding.
- **Python-code-reviewer:** No — not in this batch. The tests are the
  contract, and they import 27 names from `audit_lean_sources` and patch
  `audit_lean_sources.tomllib.loads`. Worse, the safety net is already
  broken at HEAD: 59 tests across four suites error on a missing
  `fm/lean/checkpoint_verification.json`, and one suite's fixture is a
  hardcoded Windows Downloads path (see the inspection report). A split
  verified against a red suite is unverifiable; every moved name would
  have to be taken on faith.

**Adjudication: the reviewer wins; the split is deferred, the seam map
above is the record it will follow.** An unverifiable refactor is a
rename of risk, not a reduction of it. Precondition for the split,
recorded as a fence: restore `fm/lean/checkpoint_verification.json` (or
repoint the four suites at a fixture that exists) and de-hardcode the
Downloads TSV path, so the suites run green; then split along the seam
map, rewiring the test imports and the `tomllib` patch target in the
same commit, no re-export shim.

### D2 — How much shared-helper extraction?

- **Anti-patterns:** Extract aggressively: `hashlib.sha256(...).hexdigest()`
  appears 20+ times in the monolith alone; the git-blob SHA-1 formula is
  open-coded in two checkers; the repository-root computation is
  open-coded in at least four.
- **Reviewer:** `sha256(x).hexdigest()` is an idiom, not duplication;
  wrapping it harms grep and readability. Extract only what has a name.
- **Architect:** Agrees with the reviewer, and names the two extractions
  that do have domain names: the git blob id (a formula with a spec) and
  the repository/Verifications path (an owned constant that the
  `verification` → `Verifications` rename just proved is sweep-prone).

**Adjudication: the architect's line.** Two new modules, no more:
`blob_hash.py` (`git_blob_sha1`, verified byte-equal against
`git hash-object`) now serves `check_genesis_observation.py` and
`check_passage_replays.py`; `repo_paths.py` (`REPOSITORY`,
`VERIFICATIONS`) now serves `check_repair_contracts.py` and
`check_task_bound_replays.py`. The sha256 idiom stays inline.

### D3 — Is the codec/IR split justified, or is it ceremony?

- **Anti-patterns:** Two small modules (194 + 67 lines) with overlapping
  validation is a split looking for a reason; merge them.
- **Governance-clean-arch:** The dependency already points the right
  way — codec imports IR, never the reverse — and IR has a second
  consumer (`check_task_bound_replays.py` imports `finite_report_ir`
  directly, without the codec). A kernel with two consumers is a kernel.

**Adjudication: governance wins; the split stays.** It is the one place
in the tree that already follows the dependency rule, and the model the
D1 split should copy when its precondition is met.

### D4 — One mega-checker or six `check_*.py` entry points?

- **Governance:** Six checkers, six bounded contexts (cosmos, genesis,
  passage, repair contracts, task-bound replay, tomography). Merging
  them creates the next monolith.
- **Anti-patterns:** The argparse/path/JSON boilerplate is repeated in
  each; that repetition is how the lowercase `verification` path got
  hardcoded in two places.

**Adjudication: governance on structure, anti-patterns on the shared
pieces.** The checkers stay separate with unchanged CLIs, arguments,
output formats and exit codes; the shared pieces are exactly the D2
extractions.

### D5 — `sys.path` surgery

- **Reviewer:** `tests/conftest.py` inserts `fm/code` into `sys.path` —
  the exact hack the inspector vetoes — while `pytest.ini` already sets
  `pythonpath = .`. One of them is lying about how imports resolve.
- **Governance:** Remove the insert; a single mechanism or none.

**Adjudication: remove it.** Done, and verified: test counts are
identical with the insert gone (the `pytest.ini` mechanism was the real
one). `check_passage_replays.py`'s insert for the unpackaged atlas
primitives tree stands — it is a production import, removing it breaks
the checker outright — and is recorded as a fence in the inspection
report, not silently blessed.

## What actually changed in fm/code

1. `paper_local_lean_inventory.py` arrived from `fm/lean/` (separate
   commission part). Its `ROOT = Path(__file__).resolve().parents[2]`
   is invariant under the move (`fm/lean` and `fm/code` are both two
   levels below the root); verified: identical output before/after.
2. New `repo_paths.py`, `blob_hash.py`; four checkers rewired (D2/D4).
3. `tests/conftest.py` path surgery removed (D5).
4. `check_repair_contracts.py` / `check_task_bound_replays.py` docstring
   commands updated for the `Verifications` rename.
5. This argument and `SOVIET_INSPECTION.md`.

No CLI, argument, output format or exit code changed anywhere.
Behaviour changes: none. Before: 30 files, 6,104 Python lines,
324,434 bytes. After: 35 files (the two new modules, the arrived
inventory script, these two documents), 6,260 Python lines before
these documents were counted.

Test receipts (pytest 9.2.0, Python 3.12, batches of ≤3 files per the
inspector's discipline): before and after counts are identical in
every suite — `test_refresh_math_repos` 8 passed; `test_math_placements`
21 passed + 10 subtests in a full tree (2 path-dependent failures in an
isolated copy, both pre-existing); `test_audit_lean_licenses` 6 passed /
1 failed in a full tree (pre-existing); four suites error at HEAD on
the missing checkpoint fixture (pre-existing; see inspection report).
