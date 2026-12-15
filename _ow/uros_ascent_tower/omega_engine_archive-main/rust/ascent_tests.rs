//! # Ascent Tower Composition Tests
//!
//! Cross-Lambda integration tests that verify Tower primitives compose correctly.
//! These test **mathematical properties**, not individual Lambda functionality.

#[path = "ascent_tests/lambda_501_euler_lagrange.rs"]
mod lambda_501_euler_lagrange;

#[path = "ascent_tests/numerical_benchmarks.rs"]
mod numerical_benchmarks;

#[path = "ascent_tests/bounty_547_godel.rs"]
mod bounty_547_godel;

#[path = "ascent_tests/everett_cohomology.rs"]
mod everett_cohomology;

#[path = "ascent_tests/mit_prize_metamaterial.rs"]
mod mit_prize_metamaterial;

#[path = "ascent_tests/quantum_physics_integration.rs"]
mod quantum_physics_integration;
