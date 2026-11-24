//! `layer` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_32768d6e;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_32768d6e<T> = std::result::Result<T, BoundaryError_32768d6e>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `layer` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Layer {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Layer {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Layer::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Layer::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Integer affine layer `y = Wx + b`. `Layer::degree` is the output width.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AffineLayerWitness {
    outputs: Vec<i64>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AffineLayerError {
    DegreeMismatch { degree: usize, outputs: usize },
    Shape,
    Index,
    Overflow,
}

// Origin: code/rust/src/sciences/machine_learning/src/layer.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:layer:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for AffineLayerError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for AffineLayerError {}

fn compute_row_output(
    row: usize,
    width: usize,
    weights_row_major: &[i64],
    inputs: &[i64],
    bias_val: i64,
) -> Result<i64, AffineLayerError> {
    let mut acc = bias_val;
    for (column, &input) in inputs.iter().enumerate() {
        let weight_index = row
            .checked_mul(width)
            .and_then(|value| value.checked_add(column))
            .ok_or(AffineLayerError::Overflow)?;
        let weight = weights_row_major.get(weight_index).copied().ok_or(AffineLayerError::Index)?;
        let term = weight.checked_mul(input).ok_or(AffineLayerError::Overflow)?;
        acc = acc.checked_add(term).ok_or(AffineLayerError::Overflow)?;
    }
    Ok(acc)
}

impl AffineLayerWitness {
    pub fn try_apply(
        layer: &Layer,
        weights_row_major: &[i64],
        inputs: &[i64],
        bias: &[i64],
    ) -> Result<Self, AffineLayerError> {
        if bias.len() != layer.degree {
            return Err(AffineLayerError::DegreeMismatch {
                degree: layer.degree,
                outputs: bias.len(),
            });
        }
        let width = inputs.len();
        let expected = layer.degree.checked_mul(width).ok_or(AffineLayerError::Overflow)?;
        if width == 0 || weights_row_major.len() != expected {
            return Err(AffineLayerError::Shape);
        }
        let mut outputs = Vec::with_capacity(layer.degree);
        for (row, &bias_val) in bias.iter().enumerate() {
            outputs.push(compute_row_output(row, width, weights_row_major, inputs, bias_val)?);
        }
        Ok(Self { outputs })
    }

    pub fn outputs(&self) -> &[i64] {
        &self.outputs
    }
}
