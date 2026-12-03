# GR-002 `code/` and `src/gr_l1/` Layout

## Layout

After refactoring to Clean Architecture (`gr_py_refactor.md`), all production Python modules live under `src/gr_l1/` (configured in `atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/pyproject.toml` with `pythonpath = ["src"]` and `testpaths = ["code/tests"]`), while `code/` holds tests, generated JSON receipts, this guide, and the notebook launcher.

| Path | Content |
|---|---|
| `../src/gr_l1/domain/` | Pure domain math (`cochain/`, `fences/`, `geometry/`, `presheaf/`, `regge/`, `solvers/`, `ports.py`, `result.py`; free of `scipy`/`matplotlib`) |
| `../src/gr_l1/application/` | Application orchestrators (`ddc/`, `fences/`, `pipelines/`, `regge/`, `solvers/`) |
| `../src/gr_l1/infrastructure/` | Trace persistence, Rust bridge (`regge_4d_receipt.py`), and `legacy_quarantine/` |
| `../src/gr_l1/entrypoints/` | CLI and diagnostic entrypoints (`run_notebook.py`, `claim_vs_reality.py`, `claim_vs_reality_plots.py`) |
| `code/tests/` | Pytest suite (unit/integration test modules, `conftest.py`, and `e2e/`) |
| `code/*.json` | Regenerable JSON receipts (`higgs_pure_linear_certificate.json`, `latest_ddc_trace.json`) |
| `code/run_notebook.ps1` | PowerShell launcher invoking `py -3.12 -m gr_l1.entrypoints.run_notebook` |
| `../speculative/` | Decomposed non-importable Class-C speculative physics package (excluded from `gr_l1`; see `../llm.txt`) |

## Key Modules (`src/gr_l1/`)

| File | Role |
|---|---|
| `domain/geometry/{complex.py, simplex.py, higher_simplex_assembly.py, poset.py, finite_cochain_complex.py}` | Simplicial complexes, Cayley--Menger geometry, higher-simplex assembly, posets, finite cochain complexes |
| `domain/regge/{bianchi.py, ponzano_regge.py, ponzano_regge_6j.py, walk.py, alpha_wall.py, cauchy_sandwich.py, climb.py, deficit_hexwall.py, lorentzian_regge.py, monte_carlo.py, path_kernel_lift.py}` | Regge calculus, simplicial Bianchi checks, Ponzano--Regge 6j/Schläfli bounds, five-rung walk, and wall/lorentzian/MC models |
| `domain/cochain/{dual_certificate.py, holonomy.py, l1_functor.py, l1_seminorm.py, network.py, presentation.py}` | $\ell^1$ cochain norms, dual certificates, holonomy, presentations |
| `domain/solvers/{exact_lp.py, evidence.py, finite_obstruction.py, hodge_primal_dual.py, q_obstruction.py, network_simplex/}` | Exact rational LP solver over $\mathbb{Q}$, finite obstruction and primal-dual Hodge solvers |
| `domain/fences/{high_energy.py, hodge_dirac_susy.py, hodge_split_c3.py, linear_energy_obstruction.py, barbero_immirzi.py, causal_regge_cdt.py, cosmological_ads.py, horizon_boundary.py, l1_sm_susy_proximity.py, sm_susy_proximity.py}` | High-energy quarantine fences, Hodge--Dirac linear algebra, linear-ray energy bounds, Track B fences |
| `application/regge/{l1_regge.py, wdw_constraint.py}` | $\ell^1$ Regge application layer and Wheeler--DeWitt direct-sum constraint system |
| `application/solvers/{dual_witness.py, degree2_dual_witness.py, degree_generic_residual.py, network_lp.py, phi_l1_lp.py}` | Dual-certified $\ell^1$ LP solvers |
| `application/ddc/{engine.py, router.py, cascade_solver.py, growth_iterator.py}` | Discrete Descent / DDC execution engine, cascade router, and growth iterator |
| `application/fences/l1_topological_defects.py` | LGGR / $\Lambda$ residual toys |
| `application/pipelines/{certified.py, higgs_certificate.py, pure_diagnostics.py}` | Certified pipelines, linear energy certificate, and kill-track diagnostics |
| `infrastructure/trace_recorder.py`, `infrastructure/rust_bridge/regge_4d_receipt.py` | Trace tape recorder (`latest_ddc_trace.json`) and Rust 4D Regge receipt bridge |
| `infrastructure/legacy_quarantine/{gauge_higgs_susy_derivation.py, gauge_higgs_susy_solver.py, regge_susy_saturation_solver.py, solver.py}` | Historical SUSY/Higgs quarantine modules — **do not re-promote** |
| `entrypoints/{run_notebook.py, claim_vs_reality.py, claim_vs_reality_plots.py}` | Notebook runner and claim-vs-reality diagnostics |

## Receipts written by this code

| File | Producer |
|---|---|
| `latest_ddc_trace.json` | `gr_l1.infrastructure.trace_recorder` |
| `higgs_pure_linear_certificate.json` | `gr_l1.application.pipelines.higgs_certificate` |

Both are regenerated deterministically apart from trace timestamps.

## Notebook note

The shipped reviewer notebook resides at `jupyter_notebooks/reviewer_constraint_closure_l1.ipynb`. Running `py -3.12 -m gr_l1.entrypoints.run_notebook` (or `code/run_notebook.ps1`) targets `jupyter_notebooks/reviewer_constraint_closure_l1.ipynb` by default (an optional notebook path argument may be passed directly to `py -3.12 -m gr_l1.entrypoints.run_notebook <path>`) and exits `1` with `ERROR [MISSING_NOTEBOOK]` if absent.

## Quarantine

Historical SUSY/Higgs derivation scripts reside under `src/gr_l1/infrastructure/legacy_quarantine/` and non-importable Class-C exploratory modules reside under `speculative/` (documented in `../llm.txt`). **Do not promote** quarantined modules as production claims.

## Run the suite

From `atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/`, run with Python 3.12 (`requires-python >= 3.12` in `../pyproject.toml`):

```powershell
# 1. Ordinary unit/integration acceptance suite (configured via norecursedirs to exclude open target e2e/):
py -3.12 -m pytest code/tests -p no:cacheprovider --basetemp="<scratch_tmp>"

# 2. Lean 4 kernel acceptance suite (must pass 13/13):
py -3.12 -m pytest code/tests/e2e/test_e2e_gr_lean4.py -p no:cacheprovider --basetemp="<scratch_tmp>"

# 3. Full E2E target specification suite (tracks open F4/F5/F6 obligations OMC-GR-2026-11-27-15..17; not gating unit CI):
py -3.12 -m pytest code/tests/e2e -p no:cacheprovider --basetemp="<scratch_tmp>"
```

## Non-claims

Constraint-closure toys **generate candidates**. They do **not** terminalize SM/Higgs/SUSY/$\alpha$ physics. See `../pyproject.toml`, `../salvage_assessment_20260802.md`, and `../gr_py_refactor.md`.
