# Track D checker — reuse and CI audit (PR #1530 repair, staging only)

AuthorityEffect: None. Nothing pushed. This audit touches only
`check_track_d_exact.py` (additions below) and this report. The staged
tree is the 3-file PR #1530 set (`paper.md`, this checker, and
`fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean`); no workflow file is in it.

## 1. Checker receipts

Working directory for every run: the stage root
(`~/workspace/track_d_repair2/stage/`, copied from
`~/workspace/track_d_final/stage/`). Python 3.12.3.

Before this repair (1178 lines), both modes:

```
$ python3 experiments/012_gr_sr_gm_bell_aleph_one/code/check_track_d_exact.py
PASS: 322 exact checks, 241 mutation/negative controls detected   (exit 0)
$ python3 -O experiments/012_gr_sr_gm_bell_aleph_one/code/check_track_d_exact.py
PASS: 322 exact checks, 241 mutation/negative controls detected   (exit 0)
```

Additions (49 lines, in the existing style; new section 8,
`check_margin_and_psd_boundary`, plus 4 mutation controls):

- **Det margin instance.** For `N ∈ {2, 10, 100, 1000}` (exact
  `Fraction`): `det diag(N, 1/N) = 1`,
  `inverse diag(N, 1/N) = diag(1/N, N)`, and subtracting `1/N` from
  the `(2,2)` entry gives a singular matrix (`det = 0`); plus
  `1/1000 < 1/100 < 1/10 < 1/2`. So `|det| = 1` coexists with a
  singularizing perturbation that shrinks as `N` grows. 13 checks.
- **PSD zero-diagonal boundary.** `Q(1,-1) = -2 < 0 < Q(1,1) = +2`
  for `[[0,1],[1,0]]` (indefinite, not PSD; the two `quad` values
  repeat the hidden-null witnesses, here framed as the PSD boundary,
  plus the ordering check). Instance of "zero diagonal + PSD forces
  cross entry 0": for `c ∈ {1, 1/2, -1/3}`,
  `quad([[0,c],[c,1]], (-1/c, 1)) = -1` (not PSD), while `c = 0`
  gives `det [[0,0],[0,1]] = 0` and `quad(x,y) = y^2` on four sampled
  vectors. 11 checks. Evidence class: finite exact instances; the
  sampled `c = 0` vectors do not by themselves prove PSD in general.
- **Mutation controls added:** `det diag(10,1/10) = 10` (false);
  perturbed `diag(10,0)` inverts (raises); `[[0,1/2],[1/2,1]]` is PSD
  (false, witness `(-2,1)`); `[[0,0],[0,1]] quad (1,1) = 0` (false).

After (1227 lines), both modes, outputs byte-identical between modes:

```
$ python3 experiments/012_gr_sr_gm_bell_aleph_one/code/check_track_d_exact.py
     1  source discipline scan (no floats / assert / stray imports)
    15  hidden null cross-residual (CM-P-03)
    23  Gram reference congruence (T-P-05)
    10  Schur residuals: positive / zero / negative
    14  EXP-11 active right-handed rotations
    23  reciprocal vs inverse signal maps (T-SR-03)
   163  Bell negativity 1/2, 1/4, 1/10 (T-Q-02)
    50  affine / Farkas certificates (OP-01 examples A-D)
    24  det margin diag(N,1/N) / PSD zero-diagonal boundary
    23  helper boundaries: rectangular shapes, int normalization
     0  mutation / negative controls
PASS: 346 exact checks, 245 mutation/negative controls detected   (exit 0)
$ python3 -O experiments/012_gr_sr_gm_bell_aleph_one/code/check_track_d_exact.py
PASS: 346 exact checks, 245 mutation/negative controls detected   (exit 0)
```

Net: 322 → 346 exact checks (+24), 241 → 245 controls (+4).

## 2. Reuse audit

### Search scope (local only, no GitHub fetch)

- Named mirrors: `po_aleph/stage`, `po_aleph_complete`,
  `gr090_final/stage`, `gr090_complete`, `ddc_zero/stage`,
  `ana051_reconstruct/stage`, `ana051_finish`, `pr1513_final/stage`,
  `po_external_harvest`. These stage trees are sparse diffs, not full
  repo checkouts: the five named `stage/` trees
  (po_aleph, gr090_final, ddc_zero, ana051_reconstruct, pr1513_final)
  contain only 4 Python files between them. Absence here is absence
  from the fetched/staged tree, not proof of absence from the repo.
- Wider sweep: `grep -rl --include='*.py' -E '^def (det|inverse|mmul|quad|exact_det|det_frac)\b'`
  over all 58 `~/workspace/*/stage` trees. Hits outside Track D itself:
  `gr090_mechanisms.py` (4 stage copies), `linear_projection_core.py`,
  `fermion_sign_checks.py`, `majorana_pfaffian_projection_check.py`,
  `projection_examples.py`. No other exact-matrix helper definitions.
- Import sweep for a shared module
  (`^(from|import) …(exact|common|shared|util|matrix|linalg)`) over the
  named mirrors: no hits except `import importlib.util` in a test.

### Candidates found, and why none is an importable canonical owner

| Candidate (staged path) | Overlap with this checker | Why not reusable here |
|---|---|---|
| `atlas/papers/006_…/000_general_relativity/code/python/gr090_mechanisms.py` (864 lines, GR090) | `_exact` domain validation (near-identical rule), `exact_det` | Only `det` overlaps; no inverse/mmul/mvec/quad/dot/transpose. Domain module (graphs, Lie brackets, holonomy), not a shared library. `_square_matrix` admits the empty matrix (`exact_det([]) = 1`); this checker rejects empty input — weaker boundary. Raises `InvalidExactInput`, not `CheckFailure`; the mutation harness treats any non-`CheckFailure` exception as a checker failure, so reuse needs an exception-translation wrapper. |
| `atlas/papers/000_…/ANA-008-PROJ-OBS/…/code/linear_projection_core.py` (446 lines) | `mat`, `mmul`, `matvec` names | Gaussian rationals (pairs), not `Fraction` scalars; no det/inverse/quad; no shape/domain validation (`zip` truncation; `G(float)` would accept a binary float via `Fraction(float)`). Imports `random`. Incompatible types and weaker boundaries. |
| `atlas/papers/006_…/004_sign_problem_fermions/code/sign_exact/fermion_sign_checks.py` (410 lines) | `mmul`, `transpose`, `apply` | No validation at all (indexing/`zip`); `check` is a bare `assert` (stripped under `-O`); module-level computation on import. |
| `atlas/papers/006_…/005_majorana/code/python/majorana_pfaffian_projection_check.py` (409 lines) | `det_frac`, `transpose`, `fmat_mul` | Gaussian-rational context; `det_frac` shape check is a bare `assert`, entries unvalidated (floats would pass through); no inverse/quad. |
| `atlas/papers/000_…/ANA-670-…/code/claims/projection_examples.py` (336 lines) | `det`, `rank` | Permutation-sum `det`, no validation, returns plain `int` for int input; imports `custody` and `support.phase_count` (not standalone-importable from here). |
| `atlas/papers/000_…/ANA-080-DDC/reconstruction/ddc.py` (357 lines); `experiments/common_core_controls/controls.py` (171 lines, PR #1513) | none | No matrix helpers (DDC presentations; decoder/fiber controls, no `Fraction`). `po_aleph` and `ana051*` stages contain no Python matrix code at all. |

Structural blockers, independent of semantics:

- **Standalone execution.** This checker imports only
  `ast`/`sys`/`fractions`/`math` and AST-scans itself against that
  allowlist. Run as a script, Python puts the script's own directory
  (`experiments/012_…/code/`) on `sys.path`, not the repo root, so
  importing e.g. `gr090_mechanisms` from
  `atlas/papers/006_…/code/python/` requires `sys.path` surgery
  relative to `__file__` plus an allowlist change — a cross-paper
  dependency on a GR090-owned module, fragile under any move of
  either tree.
- **No-shim rule.** The only overlap worth taking (`exact_det`, ~25
  lines) would need a wrapper restoring empty-matrix rejection and
  translating `InvalidExactInput` to `CheckFailure` — i.e. a shim
  that keeps most of the validation it was meant to delete, while
  coupling Track D to GR090's module. Net saving ≈ 0 lines, real
  coupling cost.
- **Verdict:** there is no importable canonical shared exact-arithmetic
  module in the fetched/staged tree. The duplication is real but
  shallow (each paper's checker re-implements ~100 lines of validated
  `Fraction` matrix helpers); consolidating it is a repo-level change
  (create one owner, rewire all importers, delete the copies), not
  something PR #1530's 3 files can or should do. No new library was
  built here.

### Within-file shrink assessment

No dead code: every defined function is called (name-use census over
the AST; single-use names are exactly the section entry points called
from `main`). The large sections are already table/loop-driven:
110 of the 245 controls come from 22 domain templates × 5 bad types,
and the 163 Bell checks are loop-generated. Considered and rejected:

- `quad` via `dot(v, mvec(A, v))`: saves ~1 line, adds revalidation;
  churn without benefit.
- Merging `det`/`inverse` pivot loops: they differ in the load-bearing
  way (det returns 0 on singular, inverse raises; sign/product vs
  augment/normalize/eliminate-all-rows). A flag-parameterized merge
  would obscure exactly the fail-closed distinction the controls test.
- `mmul`/`mvec`/`dot` sum generators: distinct shape contracts.

Line accounting (1227 total, after additions):

| Lines | Section |
|---:|---|
| 54 | header / docstring / imports / globals (1–54) |
| 111 | validation + check harness `_exact`…`section` (55–165) |
| 113 | matrix helpers `mat`…`sqrt_exact` (166–278) |
| 424 | domain constructions + checks 1–7 (279–702) |
| 37 | new det-margin / PSD section (703–739) |
| 45 | helper boundary positives (740–784) |
| 388 | mutation controls (785–1172) |
| 55 | self-scan + `main` (1173–1227) |

The generic, potentially shareable part (validation + matrix helpers)
is 224/1227 lines (18%); the remaining 82% is Track-D domain checks,
controls, and harness that no shared module would absorb. Retained as
is; the only growth this repair is the +49 lines of new checks.

## 3. pr-fast diagnosis

Status: **pre-existing stale workflow paths; not caused by PR #1530;
repair is a separate change; CI is not weakened here** (no workflow
file touched, nothing pushed).

Verified locally from two workflow copies in the workspace
(`pr1513_complete/work_a/pr-fast-base.yml`, sha256 `9ceabdd4…`;
`discovery_cogops/agg1282/logs/fetched_pr-fast.yml`, sha256
`40cacfc2…`; the copies differ in Woland lane paths, but the lines
below are identical in both):

- L62, L134, L162 invoke
  `python -m anomalon.omega_engine.operations.use_cases.cicd.pr_fast_gate …`
- L98: rust-cache `workspaces: omega_engine/crates_rs`;
  L112: `cargo fetch --locked --manifest-path omega_engine/crates_rs/Cargo.toml`.

Prior diagnosis (supplied, from `~/workspace/aleph_ir_finish/ci_diagnosis.md`,
PR #1500 slice; root listings and gate source were fetched then — not
re-fetched here, per instructions to avoid GitHub fetch/429 risk):

- There is no `anomalon/` (and no `omega_engine/`) at repo root on PR
  head or base main; the gate lives at
  `omega_engine_operations/use_cases/cicd/pr_fast_gate.py`, whose own
  docstring usage is
  `python omega_engine_operations/use_cases/cicd/pr_fast_gate.py --base origin/main`.
  No `PYTHONPATH`/working-directory/install step in the route job
  rescues the module path, so the route job fails at "Select lanes"
  (`ModuleNotFoundError: No module named 'anomalon'`, reproduced
  locally in that diagnosis) before any PR code runs; downstream
  lanes are skipped and the aggregate job fails on routing.
- Second stale layer, would fail next after a route fix:
  `omega_engine/crates_rs/…` (workflow L98/L112 and gate-internal
  census/evidence/provider path constants) vs the actual
  `src/omega_engine/…` layout.

Why PR #1530 cannot be the cause: its staged set is exactly 3 files
(`experiments/012_gr_sr_gm_bell_aleph_one/paper.md`,
`experiments/012_gr_sr_gm_bell_aleph_one/code/check_track_d_exact.py`,
`fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean`) — no workflow, gate, or
`omega_engine*` path — and the route job fails before PR code runs.
The checker itself passes locally in both modes (receipts above);
that is a local result, not a CI result.

Fences: which of the two local workflow copies matches the current
repo head was not verified (no fetch); the gate-location and
root-listing facts are prior-diagnosis, labelled as such; no CI run
log was read. Repair (re-anchor the three module invocations to
`omega_engine_operations.…` and the `omega_engine/crates_rs` paths to
`src/omega_engine/…`, then re-run) belongs to a separate change.
