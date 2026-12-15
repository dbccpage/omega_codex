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
