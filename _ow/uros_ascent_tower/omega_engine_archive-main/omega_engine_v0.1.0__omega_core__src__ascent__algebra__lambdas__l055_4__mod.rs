//! # L055_4 -- Structural Mechanics: Beam/Buckling/Torsion
//!
//! ```yaml
//! status: Coal
//! invariance_level: Tier 5
//! ```
//!
//! Euler-Bernoulli/Timoshenko beams, Euler/Johnson column buckling as
//! bifurcation theory, and torsion as de Rham 1-forms with Mohr's circle.
//!
//! ## Tower bridges
//! - down -> L013 (Linear algebra), L055 (Continuum mechanics)
//! - peer -> L049 (Lyapunov stability)

pub mod beam_theory;
pub mod buckling_stability;
pub mod torsion_shear;
