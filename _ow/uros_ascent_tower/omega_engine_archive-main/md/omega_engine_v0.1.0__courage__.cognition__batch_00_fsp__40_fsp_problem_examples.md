--- yaml
title: 40_fsp_problem_examples
file_name: 40_fsp_problem_examples.md
file_location: ~/anomalon_kernel/.canon/batch_00_fsp/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 2f8f58fe0906df7fcddc1d7eef9c3f70bfa225f38a212088dd4d67c7fc57723a
version: 1
---
# Fermion Sign Problem (FSP) Benchmark Catalog
*A reference set of canonical systems where the Fermion Sign Problem appears.*

Author: Generated reference list  
Date: 2026

---

# Overview

The **Fermion Sign Problem (FSP)** occurs when the configuration weights in Monte Carlo sampling are not positive-definite.  
Instead:

\[
W(C) = |W(C)| \cdot \mathrm{sign}(C)
\]

This leads to exponentially vanishing signal-to-noise ratios:

\[
\langle sign \rangle \sim e^{-\beta V \Delta f}
\]

where:

- \(V\) = system volume
- \(\beta\) = inverse temperature
- \(\Delta f\) = free energy density difference

These systems represent the **standard benchmark problems** used when evaluating algorithms or theoretical frameworks addressing the sign problem.

---

# Category 1 — Hubbard-Type Fermionic Lattice Models

## 1. 2D Hubbard Model (Away from Half Filling)

Hamiltonian:

\[
H = -t\sum_{\langle ij\rangle,\sigma} c^\dagger_{i\sigma}c_{j\sigma} + U\sum_i n_{i\uparrow}n_{i\downarrow}
\]

Sign problem appears when:

- system is **doped**
- particle-hole symmetry is broken

This is the **canonical sign problem benchmark** in condensed matter.

---

## 2. 3D Hubbard Model (Doped)

Same Hamiltonian as above but in 3D.

Sign problem becomes **severely exponential** with system size.

---

## 3. Triangular Lattice Hubbard Model

Frustrated geometry destroys sign cancellations that exist on bipartite lattices.

Important for:

- frustrated magnetism
- spin liquid research

---

## 4. Kagome Lattice Hubbard Model

Highly frustrated geometry.

Used in studies of:

- spin liquids
- exotic superconductivity

---

## 5. Honeycomb Hubbard Model (Doped)

Half filling is sign-problem-free.

Doping introduces sign instability.

---

## 6. Square Lattice Hubbard with Next-Nearest Neighbor Hopping

Adding \(t'\) breaks bipartite symmetry and introduces sign fluctuations.

---

## 7. Multi-Orbital Hubbard Model

Multiple orbitals per site increase fermion permutation complexity.

Common in:

- iron-based superconductor models.

---

## 8. Attractive Hubbard with Spin Imbalance

Normally sign-problem-free.

But becomes sign-problematic when spin populations differ.

---

# Category 2 — t-J and Strong Coupling Models

## 9. t-J Model

Derived from strong coupling limit of Hubbard model.

\[
H = -t\sum c^\dagger_i c_j + J\sum S_i \cdot S_j
\]

Sign arises due to hole motion through spin background.

---

## 10. Extended t-J Model

Includes longer-range hopping terms.

Enhances fermionic permutation effects.

---

## 11. t-J Ladder Systems

Reduced dimensionality but still exhibit sign instability.

---

# Category 3 — Frustrated Spin Systems (Fermionized)

## 12. J1-J2 Heisenberg Model

\[
H = J_1 \sum S_i\cdot S_j + J_2 \sum S_i\cdot S_k
\]

Frustration induces sign oscillations in fermion mappings.

---

## 13. Kagome Heisenberg Model

Highly frustrated lattice.

Sign problem appears in fermionic representations.

---

## 14. Triangular Antiferromagnet

Classic example of frustration-induced sign instability.

---

## 15. Pyrochlore Lattice Spin Model

3D frustration leads to severe Monte Carlo sign problems.

---

# Category 4 — Determinantal Quantum Monte Carlo Systems

## 16. DQMC Hubbard Model (General Case)

Weight:

\[
W(C) = \det M_\uparrow \det M_\downarrow
\]

Sign arises when determinants have opposite signs.

---

## 17. Hubbard-Holstein Model

Electron-phonon coupling plus electron interactions.

Sign problem depends on coupling regime.

---

## 18. Spin-Fermion Model

Coupling between fermions and fluctuating spin fields.

Widely used in high-temperature superconductivity research.

---

# Category 5 — Quantum Chemistry Hamiltonians

## 19. Hydrogen Chain Systems

Used as benchmark for auxiliary-field QMC.

Sign grows with chain length.

---

## 20. Nitrogen Molecule (N₂)

Strong correlation leads to severe sign fluctuations.

---

## 21. Carbon Dimer (C₂)

Highly correlated bonding structure.

Classic quantum chemistry benchmark.

---

## 22. Small Transition Metal Clusters

Used to test AFQMC methods.

---

# Category 6 — Lattice Gauge Theories

## 23. QCD at Finite Baryon Density

Partition function:

\[
Z = \int DA\, \det(D+\mu\gamma_0+m)e^{-S_g}
\]

Determinant becomes complex.

This is one of the **most severe known sign problems**.

---

## 24. Two-Color QCD with Chemical Potential

Used as a test case because sign problem can be partially avoided.

---

## 25. Lattice QCD with Isospin Chemical Potential

Special regime where sign problem disappears.

Used as contrast case.

---

# Category 7 — Worldline Path Integral Systems

## 26. Fermion Worldline Models

Sign arises from permutation parity of worldlines.

---

## 27. Spinless Fermions in 1D

Sign problems emerge in worldline representations.

---

## 28. Lattice Fermions with Periodic Boundary Conditions

Permutation topology causes sign oscillations.

---

# Category 8 — Topological Fermion Systems

## 29. Majorana Fermion Lattice Models

Certain models exhibit sign-free representations.

Others do not.

---

## 30. Kitaev Honeycomb Model (Perturbed)

Exactly solvable in special limit.

Perturbations introduce sign problems.

---

# Category 9 — Quantum Annealing Hamiltonians

## 31. Non-Stoquastic Transverse Field Ising Model

Sign problem arises when off-diagonal matrix elements become positive.

---

## 32. Quantum Annealing with Frustrated Couplings

Studied in quantum optimization.

---

# Category 10 — Artificial Complexity Constructions

## 33. Troyer-Wiese NP-Hard Construction

Demonstrates general sign problem is NP-hard.

---

## 34. Fermionic Spin Glass Models

Highly disordered systems produce extreme sign fluctuations.

---

## 35. Random Interaction Fermion Models

Used to test worst-case scaling.

---

# Category 11 — Special Solvable Cases (Contrast)

These models **avoid the sign problem** and are important benchmarks.

## 36. Half-Filled Hubbard on Bipartite Lattice

Particle-hole symmetry eliminates sign problem.

---

## 37. Attractive Hubbard Model (Balanced Spins)

Determinants remain positive.

---

## 38. Certain Majorana Representations

Symmetry ensures positive weights.

---

## 39. Determinantal QMC with Symmetry Constraints

Certain transformations remove sign oscillations.

---

## 40. Meron Cluster Algorithms

In special cases configurations can be paired so:

\[
W(C) + W(C') = 0
\]

leading to exact cancellation.

First introduced by:

Chandrasekharan & Wiese (1999)

---

# Summary

Approximate breakdown:

| Category | Systems |
|--------|--------|
| Hubbard-type | 8 |
| t-J models | 3 |
| Frustrated spin | 4 |
| DQMC systems | 3 |
| Quantum chemistry | 4 |
| Gauge theories | 3 |
| Worldline models | 3 |
| Topological fermions | 2 |
| Quantum annealing | 2 |
| Complexity constructions | 3 |
| Sign-free contrasts | 5 |

Total: **~40 canonical examples**

---

# Key References

- Troyer & Wiese (2005) — *Computational Complexity and Fundamental Limitations to Fermionic QMC*
- Chandrasekharan & Wiese (1999) — *Meron-Cluster Solution*
- Loh et al. (1990) — *Sign problem in Monte Carlo simulations*
- Assaad & Evertz (2008) — *Worldline and Determinantal QMC methods*