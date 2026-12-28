//! S4 physical adapter. USB origin and GPIO truth remain explicit trust assumptions.
pub mod circuit;
pub mod device;
pub mod run;
pub use device::*;
