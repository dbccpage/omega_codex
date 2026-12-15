---
title: "BOUNTY_053: Discrete Overlap Dirac Operator & Fermion Doubling"
status: "Open"
problem_id: "ANA000000053"
---

# BOUNTY_053: Discrete Overlap Dirac Operator & Fermion Doubling

## Problem Description

During the Red/Green/Blue team evaluation of Paper 004 (*Zero Modes of the Pauli Operator* and the stability of matter), we identified a critical necessity to compute the zero modes of the Dirac operator over our discrete chiral poset.

A naive translation of the continuous Weyl-Dirac operator $\not{D}$ into a discrete lattice boundary matrix triggers the **Nielsen-Ninomiya Fermion Doubling Theorem**. On a 3D lattice, a single zero mode artificially fragments into $2^3 = 8$ spurious doublers. These numerical artifacts obliterate the physical correlation to Loss-Yau stability bounds and destroy the topological index theorem.

To computationally prove the equivalence of the geometric $H^1$ tear to the Pauli zero mode natively within the Anomalon Kernel, we must construct a discrete coboundary operator that exactly preserves chiral symmetry on the lattice.

## Objectives

1. **Implement the Overlap Dirac Operator:** Design an overlap operator $D_{ov} = \frac{1}{a} (1 + \gamma_5 \frac{H}{\sqrt{H^2}})$ (where $H$ is a massive hermitian Wilson-Dirac operator) that strictly satisfies the **Ginsparg-Wilson relation**:
   $\gamma_5 D_{ov} + D_{ov} \gamma_5 = a D_{ov} \gamma_5 D_{ov}$
2. **Implement in Rust:** Ensure the operator is implemented in `anomalon_kernel/omega_core/src/catkit/` specifically as a boundary transition mapping `fermionic_complex.rs` or a specialized chiral topology file.
3. **Verify Index Theorem:** Create tests structurally verifying the equivalence between the kernel of the Overlap Dirac operator (the analytical index) and the topological index (the winding number / $H^1$ non-triviality over the finite base space).
4. **Create Hardened Lambda:** Develop a Python utility wrapper (`bounty_053_overlap_dirac.py`) inside `application/engines/hardened_lambdas/` capable of ingesting a 3D gauge field configuration (SU(2) matrices) and outputting the exact (undoubled) zero modes to demonstrate physical scaling identical to the Lieb-Thirring bounds.

## Expected Output

- Overlap Dirac operator matrices and Ginsparg-Wilson validations in Rust.
- Python lambda `bounty_053_overlap_dirac.py`.
- Documentation and result marker file in `docs/bounties/results/`.
