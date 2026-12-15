//! # The Algebra Tower
//!
//! Mathematically honest strata, each layer building on the previous.
//! Files in layer N may only import from layers ≤ N.
//!
//! ```text
//! Layer 1: Scalars      — Semiring, Ring, Field, GF(2), Boolean, Polynomial, Sign
//! Layer 2: Linear       — Module<R>, Graded, Norm, Hermitian, Rank, Distance
//! Layer 3: Homological  — Chain/Cochain, DGA, A∞, L∞, Massey, Obstruction, Operad
//! Layer 4: Category     — Category, Functor, Adjunction, Heyting, Symmetric, Poset
//! Layer 5: Sheaf/Topos  — Presheaf, Sheaf, GrothendieckTopology
//! Layer 6: Physics      — Dagger, HilbertCategory, TQFTFunctor
//! Layer 7: Research     — (reserved)
//! DSL:     Syntax       — Free DSL, F-Algebra, Catamorphism, Canonical hash/simplify
//! ```

// ── Cross-cutting: Law Checker Harness ──
pub mod quip;

// ── Layer 1: Scalar Algebra ──
pub mod scalars;

// ── Layer 2: Linear Algebra ──
pub mod linear;

// ── Layer 3: Homological Algebra ──
pub mod homological;

// ── Layer 4: Category Theory ──
pub mod category_theory;

// ── Layer 5: Sheaf / Topos ──
pub mod presheaf;
pub mod sheaf;

// ── Layer 6: Physics / Quantum / TQFT ──
pub mod physics;

// ── Layer 7: Research Adapters (reserved) ──
pub mod research;

// ── Syntax Layer: Expression DSL ──
pub mod dsl;
pub mod topology;

// Compatibility re-exports for legacy flat algebra paths.
pub use homological::differential_graded;
pub use homological::exterior;
pub use homological::higher_product_algebra;
pub use scalars::polynomial;
pub use scalars::ring;

pub mod lindblad;
pub mod multi_channel;
pub mod sbe;
