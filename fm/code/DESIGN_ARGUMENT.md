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

# Techne Code Soviet Inspector — fm/code inspection report (2026-12-26)

Target: all of `fm/code` (17 top-level scripts, `priced_features/`,
`tests/`, `pytest.ini`), inspected after the refactor recorded in
`DESIGN_ARGUMENT.md`. The Inspector tests and reports; it does not
redesign. AuthorityEffect: None.

## Decision

PASS_WITH_REQUIRED_PATCHES for the refactor itself.
VETO on the pre-existing test estate (findings I-1, I-2 below): two
suites cannot run anywhere but the author's machine, and four cannot
run at HEAD at all. Those defects predate this refactor; its own
changes introduce no new failure (before/after counts identical in
every suite).

## Gate results

| Gate | Status | Finding |
|---|---|---|
| Named tests present | PASS | 7 test files, named per checker family |
| Failure-path tests | FAIL | I-1, I-2: the failure-path suites are the broken ones |
| Trivial tests | PASS | No `assert True`, tautologies, or skips found in `tests/` |
| Self-referential tests | PASS | Tests import production modules; subjects exist |
| Mock-only claims | PASS | `patch("audit_lean_sources.tomllib.loads")` is a seam patch, not a safety claim |
| Evidence paths | FAIL | I-1: evidence path is a Windows Downloads folder |
| Sys.path hygiene (Rule 1) | PASS after patch | `tests/conftest.py` insert removed (was FAIL); two production inserts remain, fenced (I-4) |
| Filesystem isolation (Rule 3) | PASS | Tests use `tempfile`/`tmp_path` |
| Exact-type equality script | FINDINGS REFUTED | I-3 |
| Anti-pattern auditor (AP_PY_001–008) | PASS | 0 findings, before and after |
| Reviewer 50-pitfall scanner | FINDINGS | 31 findings, identical before/after; see I-5 |
| Governance inward-dependency script | PASS | No `domain` package imports an outer layer (no domain packages exist in fm/code) |
| Test isolation script | PASS | `check_test_isolation.py`: PASS |

## Veto findings (pre-existing; not introduced by this refactor)

- **I-1 VETO — data-coupled fixture.** `tests/test_audit_lean_sources.py:659`
  sets its TSV fixture to
  `C:\Users\a343o\Downloads\lean-placement-764f4a46\loose-math-counterparts.tsv`,
  a path on the author's Windows machine. The suite (35 tests) errors on
  every other machine. Required: check the TSV into the repo or generate
  it in a `tmp_path` fixture.
- **I-2 VETO — missing evidence artifact.** `fm/lean/checkpoint_verification.json`
  does not exist at HEAD (`1e5c0080`), so `test_audit_lean_sources.py`,
  `test_spine_build_receipt.py`, `test_spine_declaration_receipt.py`
  and `test_spine_research_edges.py` error at setup (59 errors total in
  a full-tree run). A suite that cannot run certifies nothing.
  Required: restore the receipt or repoint the suites at a fixture
  that exists. This is also the recorded precondition for splitting
  `audit_lean_sources.py` (DESIGN_ARGUMENT D1).
- **I-3 REFUTED — exact-type equality.** The inspector's script flags
  `finite_report_codec.Frame`, `refresh_math_repos.SourceRoot` and
  `refresh_math_repos.Repo` for lacking an explicit `__eq__` guard.
  Refutation: all three are `@dataclass`es whose generated `__eq__`
  already returns `NotImplemented` unless `other.__class__ is
  self.__class__` — the exact-type guard the rule exists to enforce is
  the dataclass default. Adding hand-written `__eq__` would replace a
  correct generated guard with a hand-rolled one. Finding rejected,
  with reason.
- **I-4 FENCED — production `sys.path` inserts.**
  `check_passage_replays.py:16` (atlas primitives tree) and
  `replay_aleph_genesis_minima.py:22` insert paths to import unpackaged
  trees. Removing them breaks both checkers today; the fix is
  packaging those trees, which is outside this commission. Recorded,
  not fixed, not hidden.
- **I-5 REQUIRED PATCHES — scanner findings (31, unchanged by the
  refactor).** 25× `ASSERT_AS_RUNTIME_CHECK`, concentrated in the
  checker scripts, where `assert` guards internal invariants rather
  than user input; 2× `LIST_CONCAT_AUGASSIGN`; 2× `TYPE_EQUALITY_CHECK`;
  1× `EXPLICIT_BOOLEAN_COMPARISON`; 1× `BROAD_EXCEPTION_CATCH`.
  Disposition: the asserts in `check_*.py` are fail-closed audit
  guards run under a pinned interpreter without `-O`; converting them
  is legitimate hygiene but is a behaviour-touching sweep across every
  checker, and this commission's adjudication (D1/D2) forbids
  unverifiable sweeps while I-2 stands. Listed as required patches for
  the follow-up that repairs I-1/I-2, not silently dropped.

## Per-file verdicts (production scripts)

| File | Verdict |
|---|---|
| `audit_lean_sources.py` | PASS_WITH_REQUIRED_PATCHES — monolith split deferred per D1; its test suites are I-1/I-2 |
| `audit_lean_licenses.py` | PASS — 6/7 tests pass in a full tree; 1 pre-existing failure (`test_altered_notice_locator_with_the_same_blob`) |
| `audit_math_placements.py` | PASS — 21 passed + 10 subtests (full tree) |
| `benchmark_finite_reports.py` | PASS — `--help` and imports verified; full run needs a Lean binary (not run) |
| `check_cosmos_experiments.py` | PASS — compiles; full run needs its experiment export (not run) |
| `check_effect_tomography_sources.py` | PASS — compiles; full run needs the full tree (not run in the isolated copy) |
| `check_genesis_observation.py` | PASS after patch — blob formula extracted to `blob_hash.py`, equality with `git hash-object` verified |
| `check_passage_replays.py` | PASS_WITH_FENCE — I-4 sys.path insert stands |
| `check_repair_contracts.py` | PASS after patch — paths owned by `repo_paths.py`; starts and reports missing sources correctly in an isolated copy |
| `check_task_bound_replays.py` | PASS after patch — same; fixture path resolves to `Verifications/` |
| `export_spine_declarations.py` | PASS — imports `lake_sources` from `audit_lean_sources` (unchanged; D1 fence covers it) |
| `finite_report_codec.py` / `finite_report_ir.py` | PASS — split upheld in D3; I-3 refuted |
| `paper_local_lean_inventory.py` | PASS — output identical before/after its move from `fm/lean/` |
| `refresh_math_repos.py` | PASS — 8/8 tests |
| `replay_aleph_genesis_minima.py` | PASS_WITH_FENCE — I-4 |
| `repo_paths.py` / `blob_hash.py` (new) | PASS — `git_blob_sha1(b"hello\n")` == `git hash-object` output `ce013625030ba8dba906f756967f9e9ca394464a` |
| `priced_features/benchmark.py` | PASS_WITH_REQUIRED_PATCHES — 2 of the I-5 asserts are here (lines 203+) |
| `tests/*` | VETO as an estate — I-1, I-2; individually: refresh 8/8, placements 21/21 (full tree), licenses 6/7 |

## Commands actually run

pytest 9.2.0 / Python 3.12 in batches of ≤3 files, before and after;
the anti-pattern auditor and the reviewer scanner over the whole
directory, before and after; the inspector's `check_test_isolation.py`
(PASS) and `check_exact_type_equality.py` (I-3); the governance
`check_inward_dependencies.py` (PASS); `--help` smokes for every
argparse entry point (all exit 0); no-args smokes for the rest (all
start; failures are missing-repo-data failures in the isolated copy,
not import failures). Full `lake build` and the Rust replay checker
were not run; claims depending on them are not made.

## Final Inspector Verdict

PASS WITH PATCHES — the refactor proceeds; the test estate is VETOED
until I-1 and I-2 are repaired, and no claim in this report certifies
the suites that could not run.
