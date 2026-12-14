//! Quantum channels (Kraus form) with the recovered floating-point refusal
//! boundary.
//!
//! Historical discipline (recovered from
//! `omega_engines/src/quantum/quantum_channel.rs`): an f64 Kraus defect never
//! admits a channel as *exact*; exact channel admission in the historical
//! estate lived in `omega_quantum_physics::exact_channel::ExactKrausChannel`.
//! We preserve the same boundary here:
//!
//! * `Channel::try_new(kraus, Admission::ExactTracePreserving)` admits only
//!   when the trace-preservation residual `sum_k K_k^† K_k - I` is *bitwise*
//!   zero (attainable for dyadic constructions such as partial traces,
//!   Pauli/unitary signed permutations and basis dephasing).
//! * `Channel::try_new(kraus, Admission::Numerical { tol, .. })` admits a
//!   channel for *diagnostic* use only; the admission is flagged.
//! * `refuse_float_admission` reproduces the historical unconditional
//!   refusal: a floating-point Kraus defect is never an exact admission.

use crate::linalg::Mat;
use crate::numeric::Cx;

#[derive(Clone, Debug, PartialEq)]
pub enum Admission {
    /// Admit only if the TP defect is bitwise zero (exact admission).
    ExactTracePreserving,
    /// Admit within tolerance for diagnostic use; carries a note.
    Numerical { tol: f64, note: &'static str },
}

impl std::fmt::Display for Admission {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Admission::ExactTracePreserving => write!(f, "exact (bitwise TP)"),
            Admission::Numerical { tol, note } => {
                write!(f, "numerical (tol {:.1e}): {}", tol, note)
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum ChannelError {
    EmptyKraus,
    ShapeMismatch { expected: (usize, usize), actual: (usize, usize) },
    FloatChannelRefused { defect: f64 },
    NotTracePreserving { defect: f64, tol: f64 },
}

impl std::fmt::Display for ChannelError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ChannelError::EmptyKraus => write!(f, "channel needs at least one Kraus operator"),
            ChannelError::ShapeMismatch { expected, actual } => write!(
                f,
                "Kraus shape mismatch: expected {:?}, got {:?}",
                expected, actual
            ),
            ChannelError::FloatChannelRefused { defect } => write!(
                f,
                "floating-point Kraus defect {:.3e} refused for exact admission",
                defect
            ),
            ChannelError::NotTracePreserving { defect, tol } => write!(
                f,
                "trace-preservation defect {:.3e} exceeds tolerance {:.1e}",
                defect, tol
            ),
        }
    }
}

impl std::error::Error for ChannelError {}

/// A Kraus channel E(rho) = sum_k K_k rho K_k^dagger.
#[derive(Clone, Debug)]
pub struct Channel {
    pub kraus: Vec<Mat>,
    pub in_dim: usize,
    pub out_dim: usize,
    pub admission: Admission,
}

impl Channel {
    /// Validate shapes and trace preservation; admit under the given mode.
    pub fn try_new(kraus: Vec<Mat>, admission: Admission) -> Result<Channel, ChannelError> {
        if kraus.is_empty() {
            return Err(ChannelError::EmptyKraus);
        }
        let out_dim = kraus[0].rows;
        let in_dim = kraus[0].cols;
        for k in &kraus {
            if k.rows != out_dim || k.cols != in_dim {
                return Err(ChannelError::ShapeMismatch {
                    expected: (out_dim, in_dim),
                    actual: (k.rows, k.cols),
                });
            }
        }
        let defect = tp_defect(&kraus, in_dim);
        match &admission {
            Admission::ExactTracePreserving => {
                if defect == 0.0 {
                    Ok(Channel { kraus, in_dim, out_dim, admission })
                } else {
                    Err(ChannelError::FloatChannelRefused { defect })
                }
            }
            Admission::Numerical { tol, .. } => {
                if defect <= *tol {
                    Ok(Channel { kraus, in_dim, out_dim, admission })
                } else {
                    Err(ChannelError::NotTracePreserving { defect, tol: *tol })
                }
            }
        }
    }

    /// The historical refusal boundary: an f64 Kraus channel is *never*
    /// admitted exactly, regardless of how small its defect is. Exact
    /// admission in this crate is reserved for bitwise-dyadic constructions.
    pub fn refuse_float_admission(kraus: Vec<Mat>) -> Result<Channel, ChannelError> {
        if kraus.is_empty() {
            return Err(ChannelError::EmptyKraus);
        }
        let in_dim = kraus[0].cols;
        let out_dim = kraus[0].rows;
        for k in &kraus {
            if k.rows != out_dim || k.cols != in_dim {
                return Err(ChannelError::ShapeMismatch {
                    expected: (out_dim, in_dim),
                    actual: (k.rows, k.cols),
                });
            }
        }
        let defect = tp_defect(&kraus, in_dim);
        Err(ChannelError::FloatChannelRefused { defect })
    }

    /// Unitary channel (exact when U is a signed permutation or other
    /// bitwise-unitary dyadic matrix).
    pub fn unitary(u: Mat, admission: Admission) -> Result<Channel, ChannelError> {
        let n = u.rows;
        Channel::try_new(vec![u], admission).map(|mut c| {
            c.in_dim = n;
            c.out_dim = n;
            c
        })
    }

    /// Non-selective (Lueders) measurement in a complete projective basis:
    /// E(rho) = sum_i P_i rho P_i. Exact for dyadic projectors.
    pub fn dephasing_basis(projectors: &[Mat], admission: Admission) -> Result<Channel, ChannelError> {
        Channel::try_new(projectors.to_vec(), admission)
    }

    /// Depolarizing channel with parameter p (numerical admission).
    pub fn depolarizing(dim: usize, p: f64) -> Result<Channel, ChannelError> {
        // Kraus: sqrt(1-p) I, sqrt(p/(d^2-1)) (d U - I) style; we use the
        // simpler Pauli-twirl form for d = 2 and the general mixture form:
        // E(rho) = (1-p) rho + p I/d. Kraus: sqrt(1-p) I, sqrt(p/d) |i><j|... 
        // We implement via Kraus {sqrt(1-p) I, sqrt(p * d) * (I/d)}:
        // K0 = sqrt(1-p) I; K1 = sqrt(p) / sqrt(d) ... careful:
        // E(rho) = (1-p) rho + (p/d) I * Tr(rho). Kraus: K0 = sqrt(1-p) I,
        // and K_{ij} = sqrt(p/d) |i><j| for all i,j. Then
        // sum K_ij rho K_ij^dagger = (p/d) sum_ij |i><j|rho|j><i| = (p/d) Tr(rho) I.
        let mut kraus = vec![Mat::identity(dim).scale((1.0 - p).sqrt())];
        for i in 0..dim {
            for j in 0..dim {
                let mut k = Mat::zeros(dim, dim);
                k.set(i, j, Cx::real((p / dim as f64).sqrt()));
                kraus.push(k);
            }
        }
        Channel::try_new(kraus, Admission::Numerical { tol: 1e-10, note: "depolarizing noise model" })
    }

    /// Partial trace channel over the subsystems NOT in `keep`
    /// (i.e. E(rho) = Tr_{not keep}(rho)). Kraus operators are the standard
    /// matrix units, entries in {0, 1}: bitwise TP, exact admission.
    pub fn partial_trace_channel(dims: &[usize], keep: &[usize]) -> Result<Channel, ChannelError> {
        let total: usize = dims.iter().product();
        let kept_dims: Vec<usize> = keep.iter().map(|&k| dims[k]).collect();
        let out_total: usize = kept_dims.iter().product();
        let traced: Vec<usize> = (0..dims.len())
            .filter(|i| !keep.contains(i))
            .collect();
        let traced_dims: Vec<usize> = traced.iter().map(|&t| dims[t]).collect();
        let tcount: usize = traced_dims.iter().product();
        let mut kraus = Vec::new();
        for tflat in 0..tcount.max(1) {
            let td = if tcount == 0 {
                Vec::new()
            } else {
                crate::linalg::decompose_index(tflat, &traced_dims)
            };
            let mut k = Mat::zeros(out_total, total);
            // K maps basis |full> -> |kept> when traced components equal t
            for full in 0..total {
                let parts = crate::linalg::decompose_index(full, dims);
                let mut matches = true;
                for (pos, &t) in traced.iter().enumerate() {
                    if parts[t] != td[pos] {
                        matches = false;
                        break;
                    }
                }
                if !matches {
                    continue;
                }
                let mut kept_parts = vec![0usize; keep.len()];
                for (pos, &kk) in keep.iter().enumerate() {
                    kept_parts[pos] = parts[kk];
                }
                let kept_flat = crate::linalg::compose_index(&kept_parts, &kept_dims);
                k.set(kept_flat, full, Cx::ONE);
            }
            kraus.push(k);
        }
        Channel::try_new(kraus, Admission::ExactTracePreserving)
    }

    /// Apply to any operator of matching dimension.
    pub fn apply(&self, m: &Mat) -> Mat {
        assert_eq!(m.rows, self.in_dim);
        assert_eq!(m.cols, self.in_dim);
        let mut out = Mat::zeros(self.out_dim, self.out_dim);
        for k in &self.kraus {
            out = out.add(&k.matmul(m).matmul(&k.adjoint()));
        }
        out
    }

    /// Heisenberg (adjoint) action on an output-space observable:
    /// R*(Q) = sum_k K_k^dagger Q K_k, an input-space observable.
    pub fn adjoint_apply(&self, q: &Mat) -> Mat {
        assert_eq!(q.rows, self.out_dim);
        assert_eq!(q.cols, self.out_dim);
        let mut out = Mat::zeros(self.in_dim, self.in_dim);
        for k in &self.kraus {
            out = out.add(&k.adjoint().matmul(q).matmul(k));
        }
        out
    }

    /// Composition `(self after inner)`: E_self(E_inner(rho)).
    pub fn compose(&self, inner: &Channel) -> Result<Channel, ChannelError> {
        if inner.out_dim != self.in_dim {
            return Err(ChannelError::ShapeMismatch {
                expected: (self.in_dim, self.in_dim),
                actual: (inner.out_dim, inner.out_dim),
            });
        }
        let mut kraus = Vec::new();
        for ko in &self.kraus {
            for ki in &inner.kraus {
                kraus.push(ko.matmul(ki));
            }
        }
        let admission = match (&self.admission, &inner.admission) {
            (Admission::ExactTracePreserving, Admission::ExactTracePreserving) => {
                Admission::ExactTracePreserving
            }
            (a, b) => {
                let tol = match (a, b) {
                    (Admission::Numerical { tol: t1, .. }, Admission::Numerical { tol: t2, .. }) => {
                        t1.max(*t2)
                    }
                    (Admission::Numerical { tol: t, .. }, _) | (_, Admission::Numerical { tol: t, .. }) => *t,
                    _ => 1e-10,
                };
                Admission::Numerical { tol, note: "composed channel" }
            }
        };
        Channel::try_new(kraus, admission)
    }
}

/// Frobenius norm of `sum_k K_k^† K_k - I`.
fn tp_defect(kraus: &[Mat], in_dim: usize) -> f64 {
    let mut acc = Mat::zeros(in_dim, in_dim);
    for k in kraus {
        acc = acc.add(&k.adjoint().matmul(k));
    }
    acc.sub(&Mat::identity(in_dim)).frob_norm()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pauli_x() -> Mat {
        Mat::from_real(2, 2, &[0.0, 1.0, 1.0, 0.0])
    }

    #[test]
    fn unitary_signed_permutation_admits_exactly() {
        let ch = Channel::unitary(pauli_x(), Admission::ExactTracePreserving);
        assert!(ch.is_ok());
    }

    #[test]
    fn float_admission_is_refused_even_for_perfect_channel() {
        // The historical boundary: even a bitwise-perfect channel is refused
        // by the dedicated float-admission entry point.
        let err = Channel::refuse_float_admission(vec![pauli_x()]);
        assert!(matches!(err, Err(ChannelError::FloatChannelRefused { .. })));
    }

    #[test]
    fn partial_trace_channel_is_exact_and_correct() {
        // 2 qubits; trace out qubit 1.
        let ch = Channel::partial_trace_channel(&[2, 2], &[0]).unwrap();
        assert_eq!(ch.admission, Admission::ExactTracePreserving);
        // rho = |psi><psi|, psi = (|00>+|01>+|10>-|11>)/2 -> Tr_B = diag(1/2,1/2)
        let psi = [Cx::real(0.5), Cx::real(0.5), Cx::real(0.5), Cx::real(-0.5)];
        let rho = crate::linalg::rank1_projector(&psi);
        let out = ch.apply(&rho);
        assert_eq!(out.get(0, 0).re, 0.5);
        assert_eq!(out.get(1, 1).re, 0.5);
        assert_eq!(out.get(0, 1).re, 0.0);
    }

    #[test]
    fn non_tp_kraus_is_rejected() {
        let k = Mat::diag(&[1.0, 0.5]);
        let err = Channel::try_new(vec![k], Admission::ExactTracePreserving);
        assert!(matches!(err, Err(ChannelError::FloatChannelRefused { .. })));
        let err2 = Channel::try_new(
            vec![Mat::diag(&[1.0, 0.5])],
            Admission::Numerical { tol: 1e-10, note: "test" },
        );
        assert!(matches!(err2, Err(ChannelError::NotTracePreserving { .. })));
    }

    #[test]
    fn dephasing_kills_offdiagonal_exactly() {
        let p0 = Mat::diag(&[1.0, 0.0]);
        let p1 = Mat::diag(&[0.0, 1.0]);
        let ch = Channel::dephasing_basis(&[p0, p1], Admission::ExactTracePreserving).unwrap();
        // rho = |+><+| = 1/2 [[1,1],[1,1]]
        let rho = Mat::from_real(2, 2, &[0.5, 0.5, 0.5, 0.5]);
        let out = ch.apply(&rho);
        assert_eq!(out.get(0, 1).re, 0.0);
        assert_eq!(out.get(0, 0).re, 0.5);
        assert_eq!(out.get(1, 1).re, 0.5);
    }

    #[test]
    fn amplitude_damping_admits_numerically_with_exact_tp_sum() {
        // gamma = 3/4: K0 = diag(1, 1/2), K1 = [[0, sqrt(3)/2],[0,0]].
        // TP: diag(1, 1/4) + diag(0, 3/4) = I exactly in f64.
        let k0 = Mat::diag(&[1.0, 0.25f64.sqrt()]);
        let mut k1 = Mat::zeros(2, 2);
        k1.set(0, 1, Cx::real(0.75f64.sqrt()));
        let ch = Channel::try_new(
            vec![k0, k1],
            Admission::Numerical { tol: 1e-12, note: "amplitude damping gamma=3/4" },
        );
        assert!(ch.is_ok());
    }
}
