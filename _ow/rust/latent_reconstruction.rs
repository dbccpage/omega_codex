// ═══════════════════════════════════════════════════════════════════
// Latent Reconstruction Trainer (Engine-like)
// ═══════════════════════════════════════════════════════════════════
//
// Extracted from solvers/solver_latent_reconstruction.rs.
//
// This is an Engine-like learning loop: it owns iteration, budget,
// and convergence checking. It produces a frozen Autoencoder artifact.
//
// ## Architectural constraints
//
// - MUST NOT be called from core pipeline (Solver/Evaluator/Pipeline)
// - Consumes trace data (UGT) or synthetic boundary observables
// - Produces: frozen Autoencoder + loss history
// - Optionally: Generator/Policy can consume trained embeddings

use nalgebra::DMatrix;

use crate::obstruction_engine::learning::autoencoder::{
    forward_full, reconstruction_loss, relu_deriv, is_linear_layer,
    Autoencoder,
};

// ─── Training Configuration ───────────────────────────────────

/// Budget and hyperparameter configuration for training.
#[derive(Debug, Clone)]
pub struct TrainingConfig {
    /// Maximum number of training epochs.
    pub max_epochs: usize,
    /// Learning rate for SGD.
    pub learning_rate: f64,
    /// Early stopping: stop if loss drops below this threshold.
    pub loss_threshold: Option<f64>,
}

impl Default for TrainingConfig {
    fn default() -> Self {
        Self {
            max_epochs: 100,
            learning_rate: 0.01,
            loss_threshold: None,
        }
    }
}

/// Result of a training run.
#[derive(Debug, Clone)]
pub struct TrainingResult {
    /// The trained model (frozen after training).
    pub model: Autoencoder,
    /// Loss at each epoch.
    pub loss_history: Vec<f64>,
    /// Number of epochs actually completed.
    pub epochs_completed: usize,
    /// Whether early stopping triggered.
    pub early_stopped: bool,
}

// ─── Backpropagation Step ──────────────────────────────────────

/// Perform one step of SGD via backpropagation on the autoencoder.
///
/// This mutates model weights — it is Engine-like, not Functional.
///
/// Returns the MSE loss for this step.
pub fn train_step(model: &mut Autoencoder, x: &DMatrix<f64>, lr: f64) -> f64 {
    let (a, z) = forward_full(model, x);
    let output = a.last().unwrap();

    // MSE Loss
    let diff = output - x;
    let batch_size = x.ncols() as f64;
    let loss = diff.map(|v| v * v).sum() / batch_size;

    // Backward pass
    let num_layers = model.num_layers();
    let mut delta = diff.scale(2.0 / batch_size);

    for i in (0..num_layers).rev() {
        if !is_linear_layer(i) {
            delta.component_mul_assign(&relu_deriv(&z[i]));
        }

        // dW = delta · a[i]ᵀ
        let dw = &delta * a[i].transpose();

        // db = sum(delta) over batch
        let db = DMatrix::from_fn(delta.nrows(), 1, |r, _| {
            let mut sum = 0.0;
            for c in 0..delta.ncols() {
                sum += delta[(r, c)];
            }
            sum
        });

        // Propagate gradient to previous layer
        if i > 0 {
            delta = model.weights[i].transpose() * &delta;
        }

        // Update weights
        model.weights[i] -= dw.scale(lr);
        model.biases[i] -= db.scale(lr);
    }

    loss
}

// ─── Training Loop (Engine-like) ───────────────────────────────

/// Train an autoencoder for holographic fidelity reconstruction.
///
/// ## Inputs
/// - `x_data`: boundary observables, shape (input_dim × batch_size)
/// - `input_dim`: dimensionality of observable space
/// - `latent_dim`: dimensionality of latent bottleneck
/// - `config`: training hyperparameters and budget
///
/// ## Outputs
/// - `TrainingResult` containing frozen model + loss history
///
/// ## Isolation
/// This function is Engine-like: it owns a learning loop with
/// explicit budget (max_epochs) and optional early stopping.
/// It MUST NOT be called from core pipeline execution.
pub fn train_holographic_fidelity(
    x_data: &DMatrix<f64>,
    input_dim: usize,
    latent_dim: usize,
    config: &TrainingConfig,
) -> TrainingResult {
    let mut model = Autoencoder::new(input_dim, latent_dim);
    let mut loss_history = Vec::new();
    let mut early_stopped = false;

    for epoch in 0..config.max_epochs {
        let loss = train_step(&mut model, x_data, config.learning_rate);
        loss_history.push(loss);

        if let Some(threshold) = config.loss_threshold {
            if loss < threshold {
                early_stopped = true;
                break;
            }
        }
    }

    TrainingResult {
        model,
        loss_history: loss_history.clone(),
        epochs_completed: loss_history.len(),
        early_stopped,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::learning::autoencoder::{reconstruct, encode, reconstruction_loss};

    #[test]
    fn training_reduces_loss() {
        let input_dim = 10;
        let latent_dim = 5;
        let batch_size = 32;
        let data = DMatrix::from_fn(input_dim, batch_size, |_, _| {
            rand::random::<f64>() * 2.0 - 1.0
        });

        let config = TrainingConfig {
            max_epochs: 100,
            learning_rate: 0.01,
            loss_threshold: None,
        };

        let result = train_holographic_fidelity(&data, input_dim, latent_dim, &config);

        assert_eq!(result.epochs_completed, 100);
        assert!(!result.early_stopped);
        assert!(
            result.loss_history.last().unwrap() < &result.loss_history[0],
            "Training should reduce loss"
        );
    }

    #[test]
    fn trained_model_produces_valid_reconstruction() {
        let input_dim = 10;
        let latent_dim = 5;
        let batch_size = 32;
        let data = DMatrix::from_fn(input_dim, batch_size, |_, _| {
            rand::random::<f64>() * 2.0 - 1.0
        });

        let config = TrainingConfig {
            max_epochs: 200,
            learning_rate: 0.01,
            loss_threshold: None,
        };

        let result = train_holographic_fidelity(&data, input_dim, latent_dim, &config);

        let x_hat = reconstruct(&result.model, &data);
        assert_eq!(x_hat.nrows(), input_dim);
        assert_eq!(x_hat.ncols(), batch_size);

        let final_loss = reconstruction_loss(&data, &x_hat);
        assert!(final_loss < result.loss_history[0], "Reconstruction should improve");
    }

    #[test]
    fn trained_model_encodes_to_latent() {
        let input_dim = 10;
        let latent_dim = 5;
        let batch_size = 16;
        let data = DMatrix::from_fn(input_dim, batch_size, |_, _| {
            rand::random::<f64>()
        });

        let config = TrainingConfig::default();
        let result = train_holographic_fidelity(&data, input_dim, latent_dim, &config);

        let z = encode(&result.model, &data);
        assert_eq!(z.nrows(), latent_dim);
        assert_eq!(z.ncols(), batch_size);
    }

    #[test]
    fn early_stopping_works() {
        let input_dim = 4;
        let latent_dim = 2;
        let batch_size = 8;
        let data = DMatrix::from_fn(input_dim, batch_size, |_, _| {
            rand::random::<f64>()
        });

        let config = TrainingConfig {
            max_epochs: 10000,
            learning_rate: 0.01,
            loss_threshold: Some(1e10), // very high threshold → stops immediately
        };

        let result = train_holographic_fidelity(&data, input_dim, latent_dim, &config);
        // Should stop early since any loss is below 1e10
        assert!(result.early_stopped);
        assert!(result.epochs_completed < 10000);
    }
}
