// ═══════════════════════════════════════════════════════════════════
// Trainers — Engine-like learning loops
// ═══════════════════════════════════════════════════════════════════
//
// Trainers contain iterative learning logic (gradient descent loops).
// They are Engine-like: they own iteration, budget, and convergence.
//
// Trainers are isolated from core pipeline execution:
//   - They consume trace data (UGT) or synthetic data
//   - They produce frozen model artifacts
//   - They MUST NOT be called from Solver/Evaluator/Pipeline

pub mod latent_reconstruction;
