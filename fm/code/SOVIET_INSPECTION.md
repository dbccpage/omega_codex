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
