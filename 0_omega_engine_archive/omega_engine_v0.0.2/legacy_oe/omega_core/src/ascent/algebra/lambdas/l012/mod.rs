pub mod heat_propagation;
pub mod pde;

// Heat kernel re-exports (inlined from former l012_1 facade).
pub use crate::ascent::lambdas::l097::sbe::spectral::{
    dirichlet_energy, heat_kernel, spectral_diffusion,
};
