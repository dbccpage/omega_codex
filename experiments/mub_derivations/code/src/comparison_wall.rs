//! The d=6 MUB wall calculation (the load-bearing theorem `max f = W`).
//!
//! Ported from the upstream Apache-2.0 `python/` modules. `attainment` is the
//! exact lower bound (`f(v*) = W`); `certificate` is the independent upper-bound
//! verifier (`max f <= W`) over the stored PSD certificate.
#[path = "wall_attainment.rs"]
pub mod attainment;
#[path = "wall_certificate.rs"]
pub mod certificate;
