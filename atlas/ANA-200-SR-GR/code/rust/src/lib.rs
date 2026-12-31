//! Rust for ANA-200 (special and general relativity). One crate, one source tree.
//!
//! * `regge_exact`, `exact_regge`: exact 4D Regge geometry over big rationals.
//! * `alpha_from_topology`: the archived alpha expression with exact bounds on pi.
//! * `null_cone`: native calculations for the null-cone review.
//! * `ship_claims`, `two_ships_videos`, `two_ships`: the Two Ships claims.
//!
//! AuthorityEffect: None.

#![forbid(unsafe_code)]

pub mod alpha_from_topology;
pub mod exact_regge;
pub mod null_cone;
pub mod regge_exact;
pub mod ship_claims;
pub mod two_ships;
pub mod two_ships_videos;
