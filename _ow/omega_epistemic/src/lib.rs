//! # omega_epistemic — Renormalization over Epistemic Fibre Bundles
//!
//! An experimental reasoning engine built from quantum mathematics (density
//! operators, channels, holonomy, interference), obstruction calculus
//! (exact SAT cores, F2 cohomological certificates, sheaf gluing, contextuality
//! witnesses) and renormalization (protected-query preservation, relevance
//! witnesses, fixed points of abstraction).
//!
//! Authority discipline (recovered from the historical omega_engines):
//! floating-point quantities are diagnostics; every acceptance verdict is
//! produced by exact discrete arithmetic and recorded in a replayable
//! ledger. Zero external dependencies; all experiments seeded.
//!
//! AuthorityEffect: None.

pub mod argument;
pub mod authority;
pub mod bundle;
pub mod channel;
pub mod coarse;
pub mod density;
pub mod engine;
pub mod linalg;
pub mod numeric;
pub mod obstruction;
pub mod prompt;
pub mod provider;
pub mod question;
pub mod rng;
pub mod search;
pub mod sign;
