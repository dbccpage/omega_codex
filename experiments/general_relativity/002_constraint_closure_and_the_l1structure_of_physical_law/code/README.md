# GR-002 `code/` — cleaned inventory

**AuthorityEffect: None**

## What happened

This folder was a **toss dump**: paper-local solvers mixed with a full nested
copy of `omega_engine` (including solver-of-solvers). That nested tree is **not**
the monorepo crate home.

## Canonical Regge toy (moved)

| Role | Canonical path |
|---|---|
| **Real boy package** | `omega_research/programs/004_projection_obstruction/021_dewitt_superspace_case_study/code/` |
| Geometry | `…/regge_geometry.py` |
| Monte Carlo (pure) | `…/regge_monte_carlo.py` |
| **Gauge-quotient test (PO-021 next test)** | `…/regge_gauge_quotient.py` |
| Tests | `…/code/tests/` |

This GR-002 folder keeps **thin re-exports**:

- `l1_regge.py` → PO-021 `regge_geometry`
- `solv_regge_monte_carlo.py` → PO-021 `regge_monte_carlo`

## Quarantine

| Path | Content |
|---|---|
| `_quarantine_vendored/omega_engine/` | Nested monorepo dump (SoS, solvers, copies) — do not import |
| `_quarantine_vendored/omega_engine_shadow/` | Former live `code/omega_engine` residual/type/witness shadow — do not import |
| `_quarantine_vendored/* copy.py` | Accidental Windows duplicate files |
| `_quarantine_vendored/solver_of_solvers.py` | Orphan SoS shim |

**Do not resurrect** quarantined trees as PROD. Residual topology uses
`omega_engine.crates.residuals.network_residual` (thin re-export:
`network_residual.py`). Regge toys use PO-021 re-exports.

## Remaining GR-002 paper-local modules (historical / diagnostic)

| File | Role |
|---|---|
| `constraint_closure_l1_structure.py` | Facade (Regge + defects + L1 functor) |
| `l1_topological_defects.py` | LGGR / Λ residual toys |
| `l1_functor.py`, `poset.py`, `growth_iterator.py` | Structural utilities |
| `dda_*.py` | Local DDA prototypes |
| `l1_sm_susy_proximity.py` | Stdlib $\ell^1$ census: uniqueness killed; SM/SUSY extra distances |
| `regge_climb.py` | Ponzano–Regge SU(2), deficit U(1), Witten $Q^2=\Delta$ |
| `regge_walk.py` | $0$–$4$ simplex fixtures, computed residuals, and explicit interpretation refusals |
| `regge_alpha_wall.py` | Hex deficit, post-hoc $248\to137$ arithmetic comparison, and a declared telescoping ansatz |
| `path_kernel_lift.py` | FOC-012 kernel fixtures; conditional PO-011 $\chi>1$ lower bound; admitted face/two-site map |
| `solv_gauge_higgs_susy*.py` | Historical SUSY ladder (failed pure tests — do not re-promote; illegal `universe_anomalonica` import) |
| `solv_regge_susy_saturation.py` | Historical Regge–SUSY bridge |
| `pure_diagnostics.py`, `claim_vs_reality*.py` | Kill-track diagnostics |
| `tests/` | Mixed suite; Regge MC tests use local re-export |

## Run Regge tests (preferred)

```powershell
python -m pytest omega_research/programs/004_projection_obstruction/021_dewitt_superspace_case_study/code/tests -q
```

## Run GR-002 residual suite (from this folder)

```powershell
$env:PYTHONPATH="solvers"
python -m pytest tests/test_l1_sm_susy_proximity.py tests/test_regge_climb.py tests/test_regge_walk.py tests/test_regge_alpha_wall.py tests/test_path_kernel_lift.py -q
```

Historical mixed suite (may import quarantined trees):

```powershell
$env:PYTHONPATH="."
python -m pytest tests -q
```

## Non-claims

Constraint-closure toys **generate candidates**. They do **not** terminalize SM/Higgs/SUSY/α physics. See package root README and salvage assessment.
