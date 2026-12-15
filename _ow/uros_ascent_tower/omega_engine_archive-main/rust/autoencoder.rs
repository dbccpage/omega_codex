// ═══════════════════════════════════════════════════════════════════
// Autoencoder — Model + Inference (Functional-like)
// ═══════════════════════════════════════════════════════════════════
//
// Layer decomposition:
//   Model:      Autoencoder struct (weights, biases) — frozen artifact
//   Inference:  forward(), encode() — pure Functional mappings
//   Loss:       reconstruction_loss() — explicit Functional
//   Training:   lives in trainers/latent_reconstruction.rs
//
// This module contains NO training loops. Training is Engine-like
// and belongs in trainers/.

use nalgebra::DMatrix;

// ─── Model (BaseType-like artifact) ────────────────────────────

/// A lightweight Multi-Layer Perceptron autoencoder for latent state
/// reconstruction. Weights are either initialized randomly or loaded
/// from a trained snapshot.
///
/// ## Architectural role
///
/// This is a **model artifact**, not an operator or solver:
/// - Once trained, it acts as a frozen Functional (pure mapping)
/// - It does NOT participate in core pipeline execution
/// - Embeddings it produces may be consumed by Generator/Policy
/// - It MUST NOT be consumed by Solver/Evaluator
#[derive(Debug, Clone)]
pub struct Autoencoder {
    /// Layer weights: [W1, W2, ..., W6] for encoder + decoder.
    /// Encoder: [W1 (64×input), W2 (32×64), W3 (latent×32)]
    /// Decoder: [W4 (32×latent), W5 (64×32), W6 (input×64)]
    pub weights: Vec<DMatrix<f64>>,
    /// Layer biases: [b1, b2, ..., b6], each (rows×1).
    pub biases: Vec<DMatrix<f64>>,
    /// Dimensionality of the latent bottleneck.
    pub latent_dim: usize,
    /// Dimensionality of the input/output.
    pub input_dim: usize,
}

/// Architecture specification for the autoencoder layers.
fn layer_shapes(input_dim: usize, latent_dim: usize) -> Vec<(usize, usize)> {
    vec![
        (64, input_dim),    // Encoder L1
        (32, 64),           // Encoder L2
        (latent_dim, 32),   // Encoder L3 (bottleneck)
        (32, latent_dim),   // Decoder L1
        (64, 32),           // Decoder L2
        (input_dim, 64),    // Decoder L3 (reconstruction)
    ]
}

impl Autoencoder {
    /// Create a new autoencoder with He-initialized random weights.
    pub fn new(input_dim: usize, latent_dim: usize) -> Self {
        let shapes = layer_shapes(input_dim, latent_dim);
        let mut weights = Vec::new();
        let mut biases = Vec::new();

        for (rows, cols) in shapes {
            let std_dev = (2.0 / cols as f64).sqrt();
            let w = DMatrix::from_fn(rows, cols, |_, _| {
                (rand::random::<f64>() * 2.0 - 1.0) * std_dev
            });
            let b = DMatrix::zeros(rows, 1);
            weights.push(w);
            biases.push(b);
        }

        Self {
            weights,
            biases,
            latent_dim,
            input_dim,
        }
    }

    /// Number of layers in the network.
    pub fn num_layers(&self) -> usize {
        self.weights.len()
    }
}

// ─── Activations ───────────────────────────────────────────────

/// ReLU activation: max(0, x).
pub fn relu(x: &DMatrix<f64>) -> DMatrix<f64> {
    x.map(|v| if v > 0.0 { v } else { 0.0 })
}

/// Derivative of ReLU for backpropagation.
pub fn relu_deriv(x: &DMatrix<f64>) -> DMatrix<f64> {
    x.map(|v| if v > 0.0 { 1.0 } else { 0.0 })
}

/// Returns true if layer `i` uses linear activation (latent + output).
pub fn is_linear_layer(i: usize) -> bool {
    i == 2 || i == 5
}

// ─── Inference (Functional-like, pure) ─────────────────────────

/// Full forward pass returning all activations (a) and pre-activations (z).
///
/// This is used by both inference and training (backprop needs z).
/// Input shape: (input_dim × batch_size).
pub fn forward_full(
    model: &Autoencoder,
    x: &DMatrix<f64>,
) -> (Vec<DMatrix<f64>>, Vec<DMatrix<f64>>) {
    let mut a = vec![x.clone()];
    let mut z = Vec::new();
    let mut curr_a = x.clone();

    for i in 0..model.num_layers() {
        let w = &model.weights[i];
        let b = &model.biases[i];

        // z = W·a + b (broadcast bias across batch)
        let mut curr_z = w * &curr_a;
        for col in 0..curr_z.ncols() {
            curr_z.set_column(col, &(curr_z.column(col) + b.column(0)));
        }
        z.push(curr_z.clone());

        // Activation: linear for latent (i=2) and output (i=5), ReLU elsewhere
        curr_a = if is_linear_layer(i) {
            curr_z
        } else {
            relu(&curr_z)
        };
        a.push(curr_a.clone());
    }

    (a, z)
}

/// Reconstruct input through the full autoencoder pipeline.
///
/// Pure Functional: `x → x̂`
///
/// Input shape: (input_dim × batch_size).
/// Output shape: (input_dim × batch_size).
pub fn reconstruct(model: &Autoencoder, x: &DMatrix<f64>) -> DMatrix<f64> {
    let (a, _) = forward_full(model, x);
    a.last().unwrap().clone()
}

/// Encode input to latent space.
///
/// Pure Functional: `x → z`
///
/// Input shape: (input_dim × batch_size).
/// Output shape: (latent_dim × batch_size).
pub fn encode(model: &Autoencoder, x: &DMatrix<f64>) -> DMatrix<f64> {
    let (a, _) = forward_full(model, x);
    // Activation after encoder layer 3 (index 3 in activations list)
    a[3].clone()
}

// ─── Loss (explicit Functional) ────────────────────────────────

/// MSE reconstruction loss: ||x - x̂||² / N.
///
/// Explicit Functional — takes raw input and reconstruction,
/// returns scalar loss value.
pub fn reconstruction_loss(x: &DMatrix<f64>, x_hat: &DMatrix<f64>) -> f64 {
    let diff = x_hat - x;
    let batch_size = x.ncols() as f64;
    diff.map(|v| v * v).sum() / batch_size
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn autoencoder_dimensions() {
        let ae = Autoencoder::new(10, 5);
        assert_eq!(ae.num_layers(), 6);
        assert_eq!(ae.weights[0].nrows(), 64);
        assert_eq!(ae.weights[0].ncols(), 10);
        assert_eq!(ae.weights[2].nrows(), 5); // latent
        assert_eq!(ae.weights[5].nrows(), 10); // output
    }

    #[test]
    fn forward_preserves_dimensions() {
        let ae = Autoencoder::new(10, 5);
        let x = DMatrix::from_fn(10, 8, |_, _| rand::random::<f64>());
        let x_hat = reconstruct(&ae, &x);
        assert_eq!(x_hat.nrows(), 10);
        assert_eq!(x_hat.ncols(), 8);
    }

    #[test]
    fn encode_produces_latent_dim() {
        let ae = Autoencoder::new(10, 5);
        let x = DMatrix::from_fn(10, 8, |_, _| rand::random::<f64>());
        let z = encode(&ae, &x);
        assert_eq!(z.nrows(), 5);
        assert_eq!(z.ncols(), 8);
    }

    #[test]
    fn loss_is_nonnegative() {
        let ae = Autoencoder::new(10, 5);
        let x = DMatrix::from_fn(10, 8, |_, _| rand::random::<f64>());
        let x_hat = reconstruct(&ae, &x);
        let loss = reconstruction_loss(&x, &x_hat);
        assert!(loss >= 0.0, "Loss must be non-negative: {}", loss);
    }

    #[test]
    fn loss_is_zero_for_identical() {
        let x = DMatrix::from_fn(10, 8, |_, _| rand::random::<f64>());
        let loss = reconstruction_loss(&x, &x);
        assert!(loss.abs() < 1e-14, "Loss should be zero: {}", loss);
    }
}
