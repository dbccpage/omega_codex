//! # L097_1_1 — Dense Matrix Arithmetic Primitives
//!
//! Extracted from L097_1 to eliminate H¹ tears caused by
//! quadruplicated matrix_multiply and duplicated linear algebra helpers.
//!
//! ## Operator
//!
//! Dense matrix arithmetic over `Vec<Vec<f64>>`: the flat linear algebra
//! substrate that chain complexes, DGLAs, and HPL all compose atop.
//!
//! ## Tower bridges
//!
//! - **down** → L013 (Linear Algebra) — future compression target
//! - **up**   → L097_1 (DGLA, BV, BRST, HPL, Derived Moduli)

pub mod dense_matrix;
