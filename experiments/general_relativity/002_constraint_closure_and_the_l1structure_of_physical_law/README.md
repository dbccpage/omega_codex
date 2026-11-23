# 002 — Constraint Closure and the ℓ¹ Structure of Physical Law

**AuthorityEffect:** `None`  
**Public class:** $\ell^1$ proximity census (not SM/Higgs/SUSY derivation)

| Surface | Path |
|---|---|
| Public cleanup PDF | `Constraint_Closure_L1_Toy_Model.pdf` |
| Historical Zenodo | <https://zenodo.org/records/20495254> |
| Salvage assessment | `docs/salvage_assessment_20260802.md` |
| **Canonical code folder** | `code/` |

## One-line thesis (cleanup)

Constraint-closure models can **generate candidates** and measure $\ell^1$ distance to named extras. They do **not** terminalize $SU(3)\times SU(2)\times U(1)$ or SUSY. See paper §11C.

## Paper Architecture

| Surface | Path | Role |
|---|---|---|
| **Rehabilitated Paper (PO-012 / GR-002)** | `002_primitive_difference_residual_quotients_and_simplex_growth.md` | **Canonical New Paper** — Load-bearing Class A core ($\Phi$ residual, simplex cell growth, PO-000 bridge). |
| **Hell of a Try Research Log** | `002_hell_of_a_try_primdiff_to_susy.md` | **Appendix A / Published Research Log** — Historical Track-A climb and Track-B pure diagnostic kills. |
| **Claim Ledger** | `002_hell_of_a_try_primdiff_to_susy_claim_ledger.md` | **Claim Ledger** — Dual-track Climb/Kill status for all HELL-C0…HELL-META claims. |
| **Regge wall → α conjecture** | `docs/regge_wall_alpha_conjecture.md` | **Conjecture Note** — Falsification checklist for Regge wall angle gaps. |

Dual track: **Climb** (prim-diff → Regge → 2-simplex → Higgs/$W$/$\alpha$/DM/BH/SUSY TeV) + **Kill** (pure tests). AuthorityEffect `None`.

**α image:** infinite 2-simplex wall at Planck scale; Regge angle gaps; observer-sum $\stackrel{?}{=}1/137.nnn$ — formalized + falsification checklist in the conjecture note.

## Code status (two copies — both real)

### 1. Canonical code folder

`code/` — **46 Python/Rust/data files**, clean code layout.

**Unique to this dump** (not in the git recovery):

| File | Size | Role |
|---|---:|---|
| `master_l1_derivation.py` | **~473 KB** | Master pipeline monologue (wave sim → Paper 000 → … → SM params) |
| `master_l1_derivation.rs` | **~68 KB** | Rust twin + embedded BLUE-agent audit JSON |
| `anomalon_selection_engine.py` | ~11 KB | Selection engine |
| `_test_defect.py` … `_test_defect4.py` | ~42 KB | Extra defect tests |
| `Distributed Symmetry…Constraints.py` | ~125 KB | Large distributed-symmetry script |

Plus the full Higgs/SUSY ladder, pure/fudged twins, diagnostics, PNGs, honest assessments.

### 2. Git recovery (structured archive)

`_recovered_from_git/` — from commit `f262e7f031`, nested `v004`/`v005/derivation_python/` layout.

**Unique to recovery:**

- Original Paper 010 md/tex (`paper_010_original/`)
- `grand_unified_theory_v001`…`v004.md`
- `RED_TEAM_000.md`, `008_gut_referee_attack_map_v001.md`

Treat **both** as **historical / diagnostic**, not authority-bearing PROD.

## Do not re-promote

Higgs Mexican-hat, SM hypercharges, EWSB 246 GeV, α→137, SUSY TeV scale — already **failed pure tests** in March 2026 (`RESULTS_SUMMARY.txt`, `FINAL_HONEST_ASSESSMENT.md` in the flat dump).

The 2026-08-21 stdlib census `code/solvers/l1_sm_susy_proximity.py` kills 3-2-1 uniqueness and records $\ell^1$ distances: min $3$ to named SM extras, $1$ from a cochain grading to named SUSY extras. Tests: `code/tests/test_l1_sm_susy_proximity.py`. No `universe_anomalonica` / `numpy` in that module.

FOC-012 / PO-011 join (same stdlib contract): many-path $Z$ is a
kernel sum; a supplied nonzero $n_e$ rules out $\chi=1$; and a declared
local/global evaluator exhibits $\Delta_E=-1$. The $1/n$ capacity
profile, face/two-site mapping, particle labels, and wall-$\alpha$
question are explicit inputs, not derived physics. Module:
`code/solvers/path_kernel_lift.py`.
