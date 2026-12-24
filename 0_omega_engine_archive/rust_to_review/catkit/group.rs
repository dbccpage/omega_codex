//! --- yaml
//! title: group
//! file_name: group.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/group.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

//! Group trait (monoid with inverses) and a couple of concrete instances.

pub trait Group: Sized + Clone {
    /// Identity element e
    fn id() -> Self;
    /// Group operation (⋅)
    fn op(self, other: Self) -> Self;
    /// Inverse (x⁻¹)
    fn inv(self) -> Self;
}

// Z under addition is a group; we use i32 and i64 for tests.
impl Group for i32 {
    #[inline] fn id() -> Self { 0 }
    #[inline] fn op(self, other: Self) -> Self { self + other }
    #[inline] fn inv(self) -> Self { -self }
}

impl Group for i64 {
    #[inline] fn id() -> Self { 0 }
    #[inline] fn op(self, other: Self) -> Self { self + other }
    #[inline] fn inv(self) -> Self { -self }
}
