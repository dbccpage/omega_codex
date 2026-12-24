//! # L059_1 — Feynman-QED: Feynman Diagrams as Symmetric Monoidal Morphisms
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Perturbative QFT — Symmetric Monoidal Category of Particle States
//! substrate: Rust
//!
//! Reformulates Feynman diagrams as morphisms in a symmetric monoidal category
//! where renormalization is a natural transformation removing divergent sub-diagrams.
//!
//! ## Categorical Structure
//!
//! Category **Feyn(QED)**:
//!   Objects = particle multi-states (tensor products of single-particle Fock spaces)
//!   Morphisms = Feynman diagrams (scattering amplitudes)
//!   Tensor product = disjoint union of external legs
//!   Braiding = particle exchange with Koszul sign (fermion antisymmetry)
//!
//! Functor **Amp**: Feyn(QED) → ℂ maps each diagram to its amplitude.
//! Natural transformation **R**: Amp_bare → Amp_ren (renormalization).
//!
//! ## H¹ Obstruction
//!
//! H¹ = |bare_amplitude| for UV-divergent loop integrals.
//! H¹ = 0 after renormalization ⟺ theory is renormalizable.
//! QED: superficial degree of divergence D = 4 - 3N_e/2 - N_γ
//!   depends only on external legs → renormalizable.
//!
//! ## Tower
//!
//! down → l059 (QFT basics: propagator, path integral)
//! down → l064 (renormalization group: beta function, fixed points)
//! down → l079 (symmetric monoidal categories: braiding, Koszul signs)
//! side → l097_2 (TQFT monoidal structure)
//! side → l097_3 (fermionic sign problem)
//! up   → l066 (TQFT: topological invariants from QFT)

pub mod feynman_qed;
