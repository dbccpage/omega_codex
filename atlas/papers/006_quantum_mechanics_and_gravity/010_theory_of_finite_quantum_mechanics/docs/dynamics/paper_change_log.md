# Change Log — U0 to Dynamics and Hamilton–Jacobi (`aleph_to_dynamics`)

**AuthorityEffect:** None.

---

## Consolidation — U0, dynamics, and relational clocks

- Integrated the supplied consolidated reading into the paper and claim ledger, preserving the existing claim IDs and continuous derivations. Added HJ-08 for the quadratic clock defect and endpoint collision, with positive clock increments for the rational minimization.
- Added finite coordinate-test, restricted-direction, two-edge momentum, quadratic action, shear, and translation witnesses to the existing Lean module. The supplied coordinate proof needed two corrections for Lean 4.33.0.
- Verified with `/workspace/work/lean-4.33.0/bin/lean HamiltonJacobi.lean` from `lean4/` (exit 0). The 26 printed public theorem audits contain no `sorryAx` or custom axioms; six are axiom-free and the others use standard Lean axioms. Continuous calculus and rational optimization remain paper-level.

## 2026-12-15 — Relational defect and image custody

- The v5 sheets now live under `_images/v5/`. The recorded manifest hashes were not recomputed.
- Ascent plates are under `_images/ascent/`. The first two plates do not use arrows.
- `HamiltonJacobi.lean` records the cleared integer defect. Lean 4.33.0 accepted that file on 2026-12-15, with no `sorryAx` on the new theorems. The rational quotient and a continuum are not constructed there.
- HJ-07 stays. The equations-of-motion derivation and the Hamilton–Jacobi derivation stay distinct.

## 2026-12-14 — Combined package `aleph_to_dynamics`

- Moved `experiments/ana_001_to_dynamics` into `experiments/ana_001_to_hamilton_jacobi` and renamed the package `experiments/010_what_is_dynamics`.
- Kept the Hamilton–Jacobi manuscript as the first part of [`paper.md`](paper.md) and the dynamics manuscript as the second part. Claim rows `HJ-01`–`HJ-07` and `DYN-01`–`DYN-08` share [`paper_claim_ledger.md`](paper_claim_ledger.md).
- The equations-of-motion line and the Hamilton–Jacobi action line stay distinct.

## 2026-12-08 (M1 Integration) — Manuscript Merge, Python Exact Solver, and Lean 4.33.0 Formalization

- **Manuscript & Ledger Merge:**
  - Merged all sections of [`ana_001_to_hamilton_jacobi.md`](ana_001_to_hamilton_jacobi.md) (`Start` with archive checkout `390666474738618844c1e81340a08f6ebf44ee05`, `Steps` 1–4, `Terms`, `Checked and paper`, `Counterexamples`, `Bound`, `Sources`) into [`paper.md`](paper.md) while keeping `ana_001_to_hamilton_jacobi.md` preserved (repairing its four broken `../../../` relative links to `../../`).
  - Unified notation across `virtual_work_from_difference.md` §§4–5 and `paper.md`: explicit Legendre Hamiltonian $H(t,q,p) = p \cdot v(t,q,p) - L(t,q,v(t,q,p))$, $(q,p)$ phase vs $(t,x)$ endpoint coordinates, $S \in C^2$ regularity for characteristics, $S(t-h, x-hv) = S(t,x) - h(S_t + \nabla_x S \cdot v) + o(h)$ expansion for compact $V$, and the explicit 1D free-particle endpoint witness $S(t,x) = m(x-x_0)^2/(2t)$ with its exact discrete Bellman excess identity (`HJ-07`).
  - Documented the exact 12 public theorems and `#print axioms` breakdown of [`VirtualWork.lean`](../../fm/lean/Math/MathematicalPhysics/VirtualWork.lean) (`HamiltonNoether`) alongside the new package-local Lean library in [`paper.md`](paper.md) and [`paper_claim_ledger.md`](paper_claim_ledger.md).
- **Python Implementation & Tests:**
  - Added [`pyproject.toml`](pyproject.toml), [`code/hamilton_jacobi.py`](code/hamilton_jacobi.py), and [`code/tests/test_hamilton_jacobi.py`](code/tests/test_hamilton_jacobi.py) implementing `U0Comparison`, `zero_verdict_signed_collision`, `solve_layered_hj` (exact `Fraction` layered DAG dynamic programming with predecessor reports, path witnesses, and unreachable-node exclusion), `coarse_report_countermodel`, `crossing_branches_witness`, and `free_particle_endpoint`.
- **Standalone Lean 4.33.0 Formalization:**
  - Added [`lean4/lean-toolchain`](lean4/lean-toolchain), [`lean4/lakefile.toml`](lean4/lakefile.toml), and [`lean4/HamiltonJacobi.lean`](lean4/HamiltonJacobi.lean) (Core Lean 4.33.0 only, zero `sorry`, zero custom axioms, 12 public theorems with `#print axioms`).

## 2026-12-08 — Initial Paper Package Scaffolding

- Added standard package directories [`code/`](code/.gitkeep), [`code/tests/`](code/tests/.gitkeep), [`lean4/`](lean4/.gitkeep), and [`docs/`](docs/.gitkeep) with `.gitkeep` placeholders.
- Authored [`paper.md`](paper.md), [`paper_claim_ledger.md`](paper_claim_ledger.md) (`HJ-01`–`HJ-06`), and this `paper_change_log.md` synthesized from [`ana_001_to_hamilton_jacobi.md`](ana_001_to_hamilton_jacobi.md) and [`virtual_work_from_difference.md`](virtual_work_from_difference.md).
- Preserved [`ana_001_to_hamilton_jacobi.md`](ana_001_to_hamilton_jacobi.md) untouched.

## Prior dynamics package log

## 2026-12-08 — Initial Paper Package Scaffolding

- Added standard package directories [`code/`](code/.gitkeep), [`code/tests/`](code/tests/.gitkeep), [`lean4/`](lean4/.gitkeep), and [`docs/`](docs/.gitkeep) with `.gitkeep` placeholders.
- Authored [`paper.md`](paper.md), [`paper_claim_ledger.md`](paper_claim_ledger.md) (`DYN-01`–`DYN-08`), and this `paper_change_log.md` synthesized from [`ana_001_to_dynamics.md`](ana_001_to_dynamics.md), [`virtual_work_from_difference.md`](virtual_work_from_difference.md), [`math_sheet_v5.md`](_images/v5/math_sheet_v5.md), and [`numerical_consistency.json`](numerical_consistency.json).
- Preserved all pre-existing scripts, manifests, PDFs, SVGs, PNGs, and notes in place without alteration.

## 2026-12-08 — Python-Only Dynamics Extension & Bridge to Everettian QM

- Added Python-only package [`code/dynamics_derivation/`](code/dynamics_derivation/__init__.py) (`u0_comparison.py`, `balance_and_hamilton.py`, `observer_pairing_and_j.py`) and unit tests [`code/tests/test_dynamics_derivation.py`](code/tests/test_dynamics_derivation.py) covering `DYN-01`–`DYN-08` and negative controls.
- Updated [`paper.md`](paper.md) and [`paper_claim_ledger.md`](paper_claim_ledger.md) with explicit executable witnesses and cross-links to [`../../atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/sources/ana_001_to_everettian_qm/paper.md`](../../atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/sources/ana_001_to_everettian_qm/paper.md), keeping [`virtual_work_from_difference.md`](virtual_work_from_difference.md) untouched.

