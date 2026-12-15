// ═══════════════════════════════════════════════════════════════════
// DEPRECATED — Moved to learning/
// ═══════════════════════════════════════════════════════════════════
//
// This module has been decomposed into:
//   - learning/autoencoder.rs       (Model + Inference + Loss)
//   - learning/trainers/latent_reconstruction.rs  (Training loop)
//
// Re-exports are provided for backward compatibility.

pub use crate::obstruction_engine::learning::autoencoder::Autoencoder;
pub use crate::obstruction_engine::learning::autoencoder::{reconstruct, encode, reconstruction_loss};
pub use crate::obstruction_engine::learning::trainers::latent_reconstruction::{
    train_holographic_fidelity, TrainingConfig, TrainingResult,
};

/// Deprecated: use `learning::trainers::latent_reconstruction` directly.
pub struct LatentReconstructionSolver;

impl LatentReconstructionSolver {
    pub fn new() -> Self {
        Self
    }

    /// Backward-compatible wrapper. Prefer `train_holographic_fidelity()` directly.
    pub fn train_holographic_fidelity(
        &self,
        x_data: &nalgebra::DMatrix<f64>,
        input_dim: usize,
        latent_dim: usize,
        epochs: usize,
        lr: f64,
    ) -> (Autoencoder, Vec<f64>) {
        let config = TrainingConfig {
            max_epochs: epochs,
            learning_rate: lr,
            loss_threshold: None,
        };
        let result = train_holographic_fidelity(x_data, input_dim, latent_dim, &config);
        (result.model, result.loss_history)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use nalgebra::DMatrix;

    #[test]
    fn backward_compat_works() {
        let input_dim = 10;
        let latent_dim = 5;
        let batch_size = 32;
        let data = DMatrix::from_fn(input_dim, batch_size, |_, _| {
            rand::random::<f64>() * 2.0 - 1.0
        });

        let solver = LatentReconstructionSolver::new();
        let (model, loss_hist) = solver.train_holographic_fidelity(
            &data, input_dim, latent_dim, 100, 0.01,
        );

        assert_eq!(loss_hist.len(), 100);
        assert!(loss_hist.last().unwrap() < &loss_hist[0]);

        let recon = reconstruct(&model, &data);
        assert_eq!(recon.nrows(), input_dim);
        assert_eq!(recon.ncols(), batch_size);
    }
}
