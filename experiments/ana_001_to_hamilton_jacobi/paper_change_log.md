# Change Log — U0 to Hamilton–Jacobi (`ana_001_to_hamilton_jacobi`)

**AuthorityEffect:** None.

---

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
- Authored [`paper.md`](paper.md), [`paper_claim_ledger.md`](paper_claim_ledger.md) (`HJ-01`–`HJ-06`), and this `paper_change_log.md` synthesized from [`ana_001_to_hamilton_jacobi.md`](ana_001_to_hamilton_jacobi.md) and [`../ana_001_to_dynamics/virtual_work_from_difference.md`](../ana_001_to_dynamics/virtual_work_from_difference.md).
- Preserved [`ana_001_to_hamilton_jacobi.md`](ana_001_to_hamilton_jacobi.md) untouched.
