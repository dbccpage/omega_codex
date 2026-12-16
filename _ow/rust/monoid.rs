// --- begin source: omega_engine_v0/monoid.rs bytes=895 sha256=8fdf009dfa40baceec22ec1b2bcbc563dcdb47b5201f7339fdefc088e0a5a8e1
//! --- yaml
//! title: monoid
//! file_name: monoid.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/monoid.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

//! Monoid trait and a couple of concrete instances.

pub trait Monoid: Sized {
    fn empty() -> Self;
    fn append(self, other: Self) -> Self;
}

impl<T> Monoid for Vec<T> {
    #[inline]
    fn empty() -> Self { Vec::new() }

    #[inline]
    fn append(mut self, other: Self) -> Self {
        // moves elements out of `other` into `self` without cloning
        self.extend(other);
        self
    }
}

impl Monoid for String {
    #[inline]
    fn empty() -> Self { String::new() }

    #[inline]
    fn append(mut self, other: Self) -> Self {
        self.push_str(&other);
        self
    }
}
// --- end source: omega_engine_v0/monoid.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__structures__monoid.rs bytes=25 sha256=6086366dbb5c8dd92740bfa404e7bf786e4e3596d7515613be95ff83a645e16e
// Stub file: monoid.rs
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__structures__monoid.rs
