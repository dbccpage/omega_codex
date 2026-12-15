//! Finite-dimensional process-matrix and indefinite-causal-order tools.
//!
//! This module implements the operational pieces that are useful in simulation:
//! Choi operators for local labs, generalized Born probabilities, causal
//! witness diagnostics, causal mixtures, and a quantum-switch toy model.
//!
//! This module enforces Hermitian PSD structure and Born-rule consistency,
//! but does not enforce full process-matrix causal constraints.
//! It deliberately does not claim full causal-separability SDP solving.

use crate::obstruction_engine::algebra::quip::monoidal::Monoidal;
use crate::obstruction_engine::algebra::quip::monoidal::{CMatrix, C64};
use crate::obstruction_engine::constants::numeric_constants::EPSILON_QUANTUM_EIGEN;
use crate::obstruction_engine::types::quip::quantum_types::CVector;
use nalgebra::{DMatrix, SymmetricEigen};
use std::fmt;

const DEFAULT_TOLERANCE: f64 = 1e-9;

#[derive(Debug, Clone, PartialEq)]
pub enum ProcessMatrixError {
    EmptyLabs,
    EmptyKrausSet,
    NonSquareMatrix { rows: usize, cols: usize },
    DimensionMismatch { expected: usize, got: usize },
    NonHermitian { max_error: f64 },
    NotPositive { min_eigenvalue: f64 },
    NonTracePreserving { max_error: f64 },
    InvalidProbability { value: f64 },
    InvalidMixtureWeights { a_before_b: f64, b_before_a: f64 },
    InvalidState(String),
    InvalidUnitary { max_error: f64 },
}

impl fmt::Display for ProcessMatrixError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyLabs => write!(f, "process matrix must include at least one lab"),
            Self::EmptyKrausSet => write!(f, "Choi operator requires at least one Kraus operator"),
            Self::NonSquareMatrix { rows, cols } => {
                write!(f, "matrix must be square, got {rows}x{cols}")
            }
            Self::DimensionMismatch { expected, got } => {
                write!(f, "dimension mismatch: expected {expected}, got {got}")
            }
            Self::NonHermitian { max_error } => {
                write!(f, "operator is not Hermitian, max error {max_error}")
            }
            Self::NotPositive { min_eigenvalue } => {
                write!(f, "operator is not positive semidefinite, min eigenvalue {min_eigenvalue}")
            }
            Self::NonTracePreserving { max_error } => {
                write!(f, "instrument is not trace-preserving, max error {max_error}")
            }
            Self::InvalidProbability { value } => {
                write!(f, "Born rule produced invalid probability {value}")
            }
            Self::InvalidMixtureWeights {
                a_before_b,
                b_before_a,
            } => write!(
                f,
                "causal mixture weights must be nonnegative and sum to one, got {a_before_b}, {b_before_a}"
            ),
            Self::InvalidState(msg) => write!(f, "invalid state: {msg}"),
            Self::InvalidUnitary { max_error } => {
                write!(f, "unitary check failed, max error {max_error}")
            }
        }
    }
}

impl std::error::Error for ProcessMatrixError {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LabIoDim {
    pub input_dim: usize,
    pub output_dim: usize,
}

impl LabIoDim {
    pub fn new(input_dim: usize, output_dim: usize) -> Result<Self, ProcessMatrixError> {
        if input_dim == 0 {
            return Err(ProcessMatrixError::DimensionMismatch {
                expected: 1,
                got: 0,
            });
        }
        if output_dim == 0 {
            return Err(ProcessMatrixError::DimensionMismatch {
                expected: 1,
                got: 0,
            });
        }
        Ok(Self {
            input_dim,
            output_dim,
        })
    }

    pub fn total_dim(&self) -> usize {
        self.input_dim * self.output_dim
    }
}

#[derive(Debug, Clone)]
pub struct ChoiOperator {
    matrix: CMatrix,
    input_dim: usize,
    output_dim: usize,
    tolerance: f64,
}

impl ChoiOperator {
    pub fn from_kraus(
        input_dim: usize,
        output_dim: usize,
        kraus_ops: &[CMatrix],
    ) -> Result<Self, ProcessMatrixError> {
        Self::from_kraus_with_tolerance(input_dim, output_dim, kraus_ops, DEFAULT_TOLERANCE)
    }

    pub fn from_kraus_with_tolerance(
        input_dim: usize,
        output_dim: usize,
        kraus_ops: &[CMatrix],
        tolerance: f64,
    ) -> Result<Self, ProcessMatrixError> {
        if kraus_ops.is_empty() {
            return Err(ProcessMatrixError::EmptyKrausSet);
        }
        let mut choi = CMatrix::zeros(input_dim * output_dim, input_dim * output_dim);
        for k in kraus_ops {
            if k.nrows() != output_dim || k.ncols() != input_dim {
                return Err(ProcessMatrixError::DimensionMismatch {
                    expected: input_dim * output_dim,
                    got: k.nrows() * k.ncols(),
                });
            }
            let v = vectorize_kraus(k, input_dim, output_dim);
            choi += &v * v.adjoint();
        }
        Self::from_matrix_with_tolerance(input_dim, output_dim, choi, tolerance)
    }

    pub fn from_matrix(
        input_dim: usize,
        output_dim: usize,
        matrix: CMatrix,
    ) -> Result<Self, ProcessMatrixError> {
        Self::from_matrix_with_tolerance(input_dim, output_dim, matrix, DEFAULT_TOLERANCE)
    }

    pub fn from_matrix_with_tolerance(
        input_dim: usize,
        output_dim: usize,
        matrix: CMatrix,
        tolerance: f64,
    ) -> Result<Self, ProcessMatrixError> {
        ensure_square(&matrix)?;
        let expected = input_dim * output_dim;
        if matrix.nrows() != expected {
            return Err(ProcessMatrixError::DimensionMismatch {
                expected,
                got: matrix.nrows(),
            });
        }
        let tolerance = tolerance.max(EPSILON_QUANTUM_EIGEN);
        ensure_hermitian_positive(&matrix, tolerance)?;
        Ok(Self {
            matrix,
            input_dim,
            output_dim,
            tolerance,
        })
    }

    pub fn unitary(unitary: &CMatrix) -> Result<Self, ProcessMatrixError> {
        ensure_square(unitary)?;
        let dim = unitary.nrows();
        let defect = max_entry_norm(&(unitary.adjoint() * unitary - identity(dim)));
        if defect > DEFAULT_TOLERANCE {
            return Err(ProcessMatrixError::InvalidUnitary { max_error: defect });
        }
        Self::from_kraus(dim, dim, &[unitary.clone()])
    }

    pub fn matrix(&self) -> &CMatrix {
        &self.matrix
    }

    pub fn lab_dim(&self) -> LabIoDim {
        LabIoDim {
            input_dim: self.input_dim,
            output_dim: self.output_dim,
        }
    }

    pub fn is_trace_preserving(&self) -> bool {
        self.trace_preserving_defect() <= self.tolerance
    }

    pub fn trace_preserving_defect(&self) -> f64 {
        let traced = partial_trace_output(&self.matrix, self.input_dim, self.output_dim);
        max_entry_norm(&(traced - identity(self.input_dim)))
    }
}

#[derive(Debug, Clone)]
pub struct ProcessMatrix {
    matrix: CMatrix,
    labs: Vec<LabIoDim>,
    tolerance: f64,
}

impl ProcessMatrix {
    pub fn new(matrix: CMatrix, labs: Vec<LabIoDim>) -> Result<Self, ProcessMatrixError> {
        Self::with_tolerance(matrix, labs, DEFAULT_TOLERANCE)
    }

    pub fn with_tolerance(
        matrix: CMatrix,
        labs: Vec<LabIoDim>,
        tolerance: f64,
    ) -> Result<Self, ProcessMatrixError> {
        if labs.is_empty() {
            return Err(ProcessMatrixError::EmptyLabs);
        }
        ensure_square(&matrix)?;
        let expected = labs.iter().map(LabIoDim::total_dim).product::<usize>();
        if matrix.nrows() != expected {
            return Err(ProcessMatrixError::DimensionMismatch {
                expected,
                got: matrix.nrows(),
            });
        }
        let tolerance = tolerance.max(EPSILON_QUANTUM_EIGEN);
        ensure_hermitian_positive(&matrix, tolerance)?;
        Ok(Self {
            matrix,
            labs,
            tolerance,
        })
    }

    pub fn normalized_positive(
        matrix: CMatrix,
        labs: Vec<LabIoDim>,
    ) -> Result<Self, ProcessMatrixError> {
        let trace = matrix.trace().re;
        if trace <= EPSILON_QUANTUM_EIGEN || !trace.is_finite() {
            return Err(ProcessMatrixError::InvalidProbability { value: trace });
        }
        Self::new(matrix / C64::new(trace, 0.0), labs)
    }

    pub fn matrix(&self) -> &CMatrix {
        &self.matrix
    }

    pub fn labs(&self) -> &[LabIoDim] {
        &self.labs
    }

    /// Generalized Born rule: P(local outcomes) = Tr[(M_1 tensor ... tensor M_n) W].
    pub fn generalized_born_probability(
        &self,
        local_ops: &[ChoiOperator],
    ) -> Result<f64, ProcessMatrixError> {
        if local_ops.len() != self.labs.len() {
            return Err(ProcessMatrixError::DimensionMismatch {
                expected: self.labs.len(),
                got: local_ops.len(),
            });
        }
        for (expected, op) in self.labs.iter().zip(local_ops.iter()) {
            if *expected != op.lab_dim() {
                return Err(ProcessMatrixError::DimensionMismatch {
                    expected: expected.total_dim(),
                    got: op.lab_dim().total_dim(),
                });
            }
        }

        let effect = tensor_all(
            local_ops
                .iter()
                .map(|op| op.matrix())
                .collect::<Vec<_>>()
                .as_slice(),
        );
        let value = (effect * &self.matrix).trace();
        if value.im.abs() > self.tolerance {
            return Err(ProcessMatrixError::InvalidProbability { value: value.re });
        }
        if value.re < -self.tolerance {
            return Err(ProcessMatrixError::InvalidProbability { value: value.re });
        }
        Ok(value.re.max(0.0))
    }

    pub fn witness_value(&self, witness: &CMatrix) -> Result<f64, ProcessMatrixError> {
        ensure_square(witness)?;
        if witness.nrows() != self.matrix.nrows() {
            return Err(ProcessMatrixError::DimensionMismatch {
                expected: self.matrix.nrows(),
                got: witness.nrows(),
            });
        }
        Ok((witness * &self.matrix).trace().re)
    }

    /// Causal witnesses are conventionally chosen so a negative value detects
    /// Computes Tr(W * process) and returns true if it is significantly negative.
    /// Note: This tests for a witness violation under this implementation,
    /// not a certified non-causal process in the physics sense.
    pub fn violates_witness_constraint(
        &self,
        witness: &CMatrix,
    ) -> Result<bool, ProcessMatrixError> {
        Ok(self.witness_value(witness)? < -self.tolerance)
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum CausalOrder {
    ABeforeB,
    BBeforeA,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct CausalMixture {
    pub a_before_b: f64,
    pub b_before_a: f64,
}

impl CausalMixture {
    pub fn new(a_before_b: f64, b_before_a: f64) -> Result<Self, ProcessMatrixError> {
        let sum = a_before_b + b_before_a;
        if a_before_b < 0.0 || b_before_a < 0.0 || (sum - 1.0).abs() > DEFAULT_TOLERANCE {
            return Err(ProcessMatrixError::InvalidMixtureWeights {
                a_before_b,
                b_before_a,
            });
        }
        Ok(Self {
            a_before_b,
            b_before_a,
        })
    }

    pub fn fixed(order: CausalOrder) -> Self {
        match order {
            CausalOrder::ABeforeB => Self {
                a_before_b: 1.0,
                b_before_a: 0.0,
            },
            CausalOrder::BBeforeA => Self {
                a_before_b: 0.0,
                b_before_a: 1.0,
            },
        }
    }

    pub fn is_fixed_order(&self) -> bool {
        self.a_before_b <= DEFAULT_TOLERANCE || self.b_before_a <= DEFAULT_TOLERANCE
    }

    pub fn violates_causal_bound(score: f64, causal_bound: f64) -> bool {
        score > causal_bound + DEFAULT_TOLERANCE
    }
}

pub struct QuantumSwitch;

impl QuantumSwitch {
    /// Apply U_A and U_B in a coherent control superposition of orders.
    ///
    /// Output basis is control-major: |0> branch stores U_B U_A |psi>, and
    /// |1> branch stores U_A U_B |psi>.
    pub fn apply(
        target: &CVector,
        control: &CVector,
        u_a: &CMatrix,
        u_b: &CMatrix,
    ) -> Result<CVector, ProcessMatrixError> {
        ensure_square(u_a)?;
        ensure_square(u_b)?;
        if u_a.nrows() != u_b.nrows() {
            return Err(ProcessMatrixError::DimensionMismatch {
                expected: u_a.nrows(),
                got: u_b.nrows(),
            });
        }
        let target_dim = u_a.nrows();
        if target.len() != target_dim {
            return Err(ProcessMatrixError::DimensionMismatch {
                expected: target_dim,
                got: target.len(),
            });
        }
        if control.len() != 2 {
            return Err(ProcessMatrixError::DimensionMismatch {
                expected: 2,
                got: control.len(),
            });
        }
        ensure_unitary(u_a)?;
        ensure_unitary(u_b)?;

        let target = normalize_state(target)?;
        let control = normalize_state(control)?;
        let branch_ab = u_b * (u_a * target.clone());
        let branch_ba = u_a * (u_b * target);

        let mut out = CVector::zeros(2 * target_dim);
        for i in 0..target_dim {
            out[i] = control[0] * branch_ab[i];
            out[target_dim + i] = control[1] * branch_ba[i];
        }
        normalize_state(&out)
    }

    pub fn reduced_control_density(
        switch_state: &CVector,
        target_dim: usize,
    ) -> Result<CMatrix, ProcessMatrixError> {
        if switch_state.len() != 2 * target_dim {
            return Err(ProcessMatrixError::DimensionMismatch {
                expected: 2 * target_dim,
                got: switch_state.len(),
            });
        }
        let mut rho = CMatrix::zeros(2, 2);
        for c1 in 0..2 {
            for c2 in 0..2 {
                let mut sum = C64::new(0.0, 0.0);
                for t in 0..target_dim {
                    sum += switch_state[c1 * target_dim + t]
                        * switch_state[c2 * target_dim + t].conj();
                }
                rho[(c1, c2)] = sum;
            }
        }
        Ok(rho)
    }

    pub fn order_coherence(
        switch_state: &CVector,
        target_dim: usize,
    ) -> Result<f64, ProcessMatrixError> {
        let rho_c = Self::reduced_control_density(switch_state, target_dim)?;
        Ok(rho_c[(0, 1)].norm())
    }
}

fn ensure_square(matrix: &CMatrix) -> Result<(), ProcessMatrixError> {
    if matrix.nrows() != matrix.ncols() {
        return Err(ProcessMatrixError::NonSquareMatrix {
            rows: matrix.nrows(),
            cols: matrix.ncols(),
        });
    }
    Ok(())
}

fn ensure_unitary(matrix: &CMatrix) -> Result<(), ProcessMatrixError> {
    ensure_square(matrix)?;
    let defect = max_entry_norm(&(matrix.adjoint() * matrix - identity(matrix.nrows())));
    if defect > DEFAULT_TOLERANCE {
        return Err(ProcessMatrixError::InvalidUnitary { max_error: defect });
    }
    Ok(())
}

fn ensure_hermitian_positive(matrix: &CMatrix, tolerance: f64) -> Result<(), ProcessMatrixError> {
    let hermitian_error = max_entry_norm(&(matrix - matrix.adjoint()));
    if hermitian_error > tolerance {
        return Err(ProcessMatrixError::NonHermitian {
            max_error: hermitian_error,
        });
    }
    let min_eigenvalue = min_hermitian_eigenvalue(matrix);
    if min_eigenvalue < -tolerance {
        return Err(ProcessMatrixError::NotPositive { min_eigenvalue });
    }
    Ok(())
}

fn identity(dim: usize) -> CMatrix {
    let mut id = CMatrix::zeros(dim, dim);
    for i in 0..dim {
        id[(i, i)] = C64::new(1.0, 0.0);
    }
    id
}

fn max_entry_norm(matrix: &CMatrix) -> f64 {
    matrix.iter().map(|z| z.norm()).fold(0.0_f64, f64::max)
}

fn min_hermitian_eigenvalue(matrix: &CMatrix) -> f64 {
    let block = complex_to_real_block(matrix);
    let eig = SymmetricEigen::new(block);
    eig.eigenvalues
        .iter()
        .copied()
        .fold(f64::INFINITY, f64::min)
}

fn complex_to_real_block(matrix: &CMatrix) -> DMatrix<f64> {
    let n = matrix.nrows();
    let mut block = DMatrix::zeros(2 * n, 2 * n);
    for i in 0..n {
        for j in 0..n {
            let z = matrix[(i, j)];
            block[(i, j)] = z.re;
            block[(i, j + n)] = -z.im;
            block[(i + n, j)] = z.im;
            block[(i + n, j + n)] = z.re;
        }
    }
    block
}

fn vectorize_kraus(k: &CMatrix, input_dim: usize, output_dim: usize) -> CVector {
    let mut v = CVector::zeros(input_dim * output_dim);
    for input in 0..input_dim {
        for output in 0..output_dim {
            v[input * output_dim + output] = k[(output, input)];
        }
    }
    v
}

fn partial_trace_output(matrix: &CMatrix, input_dim: usize, output_dim: usize) -> CMatrix {
    let mut out = CMatrix::zeros(input_dim, input_dim);
    for i in 0..input_dim {
        for j in 0..input_dim {
            let mut sum = C64::new(0.0, 0.0);
            for output in 0..output_dim {
                let row = i * output_dim + output;
                let col = j * output_dim + output;
                sum += matrix[(row, col)];
            }
            out[(i, j)] = sum;
        }
    }
    out
}

fn tensor_all(mats: &[&CMatrix]) -> CMatrix {
    mats.iter()
        .skip(1)
        .fold((*mats[0]).clone(), |acc, matrix| acc.tensor(matrix))
}

fn norm_sqr(psi: &CVector) -> f64 {
    psi.iter().map(|z| z.norm_sqr()).sum()
}

fn normalize_state(psi: &CVector) -> Result<CVector, ProcessMatrixError> {
    let norm = norm_sqr(psi).sqrt();
    if norm <= EPSILON_QUANTUM_EIGEN || !norm.is_finite() {
        return Err(ProcessMatrixError::InvalidState(
            "state norm is zero or non-finite".to_string(),
        ));
    }
    Ok(psi / C64::new(norm, 0.0))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ket(entries: &[C64]) -> CVector {
        CVector::from_column_slice(entries)
    }

    fn projector(v: &CVector) -> CMatrix {
        v * v.adjoint()
    }

    fn pauli_x() -> CMatrix {
        let mut x = CMatrix::zeros(2, 2);
        x[(0, 1)] = C64::new(1.0, 0.0);
        x[(1, 0)] = C64::new(1.0, 0.0);
        x
    }

    fn pauli_z() -> CMatrix {
        let mut z = CMatrix::zeros(2, 2);
        z[(0, 0)] = C64::new(1.0, 0.0);
        z[(1, 1)] = C64::new(-1.0, 0.0);
        z
    }

    #[test]
    fn choi_unitary_is_trace_preserving() {
        let choi = ChoiOperator::unitary(&pauli_x()).unwrap();

        assert!(choi.is_trace_preserving());
        assert!(choi.trace_preserving_defect() < 1e-10);
    }

    #[test]
    fn generalized_born_rule_scores_matching_local_events() {
        let lab_a = LabIoDim::new(1, 2).unwrap();
        let lab_b = LabIoDim::new(1, 2).unwrap();
        let a0 = ChoiOperator::from_kraus(
            1,
            2,
            &[CMatrix::from_column_slice(
                2,
                1,
                &[C64::new(1.0, 0.0), C64::new(0.0, 0.0)],
            )],
        )
        .unwrap();
        let b1 = ChoiOperator::from_kraus(
            1,
            2,
            &[CMatrix::from_column_slice(
                2,
                1,
                &[C64::new(0.0, 0.0), C64::new(1.0, 0.0)],
            )],
        )
        .unwrap();
        let b0 = ChoiOperator::from_kraus(
            1,
            2,
            &[CMatrix::from_column_slice(
                2,
                1,
                &[C64::new(1.0, 0.0), C64::new(0.0, 0.0)],
            )],
        )
        .unwrap();

        let w = a0.matrix().tensor(b1.matrix());
        let process = ProcessMatrix::new(w, vec![lab_a, lab_b]).unwrap();

        let matching = process
            .generalized_born_probability(&[a0.clone(), b1])
            .unwrap();
        let mismatched = process.generalized_born_probability(&[a0, b0]).unwrap();

        assert!((matching - 1.0).abs() < 1e-10);
        assert!(mismatched < 1e-10);
    }

    #[test]
    fn negative_causal_witness_detects_process() {
        let lab = LabIoDim::new(1, 2).unwrap();
        let state = ket(&[C64::new(1.0, 0.0), C64::new(0.0, 0.0)]);
        let w = projector(&state);
        let witness = -w.clone();
        let process = ProcessMatrix::new(w, vec![lab]).unwrap();

        assert!((process.witness_value(&witness).unwrap() + 1.0).abs() < 1e-10);
        assert!(process.violates_witness_constraint(&witness).unwrap());
    }

    #[test]
    fn causal_mixture_validates_fixed_and_probabilistic_order() {
        let fixed = CausalMixture::fixed(CausalOrder::ABeforeB);
        let mixed = CausalMixture::new(0.25, 0.75).unwrap();

        assert!(fixed.is_fixed_order());
        assert!(!mixed.is_fixed_order());
        assert!(CausalMixture::violates_causal_bound(0.81, 0.75));
    }

    #[test]
    fn quantum_switch_has_order_coherence_for_superposed_control() {
        let target = ket(&[C64::new(1.0, 0.0), C64::new(0.0, 0.0)]);
        let inv_sqrt2 = 1.0 / 2.0_f64.sqrt();
        let control = ket(&[C64::new(inv_sqrt2, 0.0), C64::new(inv_sqrt2, 0.0)]);

        let switched = QuantumSwitch::apply(&target, &control, &pauli_x(), &pauli_z()).unwrap();
        let coherence = QuantumSwitch::order_coherence(&switched, 2).unwrap();

        assert!((norm_sqr(&switched) - 1.0).abs() < 1e-10);
        assert!((coherence - 0.5).abs() < 1e-10);
    }

    #[test]
    fn quantum_switch_fixed_control_has_no_order_coherence() {
        let target = ket(&[C64::new(1.0, 0.0), C64::new(0.0, 0.0)]);
        let control = ket(&[C64::new(1.0, 0.0), C64::new(0.0, 0.0)]);

        let switched = QuantumSwitch::apply(&target, &control, &pauli_x(), &pauli_z()).unwrap();
        let coherence = QuantumSwitch::order_coherence(&switched, 2).unwrap();

        assert!(coherence < 1e-10);
    }
}
