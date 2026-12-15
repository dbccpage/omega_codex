// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l151__compress.rs bytes=313 sha256=b1a7f671ac6cea946a8abc634bfb80f5370396716d032f2d965f685867d44966
use crate::ascent::lambdas::l151::uros::Compress;

pub trait FAlgebra<F, A> {
    fn evaluate(&self, f: F) -> A;
}

pub fn uros_finitary_initial_algebra() -> Compress {
    // Replaces datalog_stratified_negation.rs
    Compress::new(crate::ascent::lambdas::l151::uros::TypesToposPresheaf::default())
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l151__compress.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__compress.rs bytes=265 sha256=0aa57cdf51f0846a7cb7f108cf0bc5ed1f71fe3374c57ca19bf5e2a882c73d45
use crate::ascent::lambdas::l151::uros::Compress;

pub trait FAlgebra<F, A> {
    fn evaluate(&self, f: F) -> A;
}

pub fn uros_finitary_initial_algebra() -> Compress {
    Compress::new(crate::ascent::lambdas::l151::uros::TypesToposPresheaf::default())
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__compress.rs
