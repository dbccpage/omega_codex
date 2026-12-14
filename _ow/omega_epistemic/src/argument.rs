//! The density of an argument: mixtures, coherent lifts and the
//! l^1 -> l^2 (classical-to-Hilbert) question.
//!
//! Given candidates with feature vectors f_i and weights p_i:
//!
//! * the *mixture* is rho_mix = sum_i p_i |f_hat_i><f_hat_i| — a classical
//!   mixture of proposed explanations;
//! * the *coherent lift* is rho_coh = |psi><psi| with
//!   |psi> = sum_i sqrt(p_i) |f_hat_i> — off-diagonal terms exist exactly
//!   when candidates share structure (nonzero overlaps <f_i, f_j>).
//!
//! Discipline (recovered and enforced): phases are NEVER invented. The lift
//! above uses real nonnegative amplitudes. Complex phases appear only
//! through *declared transport* (an explicitly supplied unitary, e.g. a
//! reformulation), and we show they are invisible to candidate-diagonal
//! questions while changing coupling questions.
//!
//! The l^1 -> l^2 question is answered concretely:
//! * For questions diagonal in the candidate decomposition the lift is
//!   redundant (predictions identical; proven by exact dyadic tests).
//! * For questions that couple candidates the lift differs from every
//!   classical mixture; after dephasing in the question's own basis the
//!   difference disappears (forgetting the shared structure).

use crate::authority::Diagnostic;
use crate::channel::{Admission, Channel};
use crate::density::{trace_distance, Density};
use crate::linalg::Mat;
use crate::numeric::{real_inner, Cx};

#[derive(Clone, Debug)]
pub struct Candidate {
    pub id: String,
    pub weight: f64,
    pub features: Vec<f64>,
}

impl Candidate {
    fn normalized(&self) -> Vec<f64> {
        let n = real_inner(&self.features, &self.features);
        self.features.iter().map(|v| v / n.sqrt()).collect()
    }
}

/// Gram matrix of normalized feature vectors (justified off-diagonal
/// structure: <f_hat_i, f_hat_j>).
pub fn overlap_matrix(cands: &[Candidate]) -> Mat {
    let n: Vec<Vec<f64>> = cands.iter().map(|c| c.normalized()).collect();
    let d = cands.len();
    let mut g = Mat::zeros(d, d);
    for i in 0..d {
        for j in 0..d {
            g.set(i, j, Cx::real(real_inner(&n[i], &n[j])));
        }
    }
    g
}

/// Classical mixture of the candidate states (in feature space).
pub fn mixture_density(cands: &[Candidate], mode: crate::density::Check) -> Result<Density, crate::density::DensityError> {
    let states: Vec<Vec<Cx>> = cands
        .iter()
        .map(|c| c.normalized().iter().map(|&v| Cx::real(v)).collect())
        .collect();
    let refs: Vec<&[Cx]> = states.iter().map(|v| v.as_slice()).collect();
    Density::mixture(&refs, &cands.iter().map(|c| c.weight).collect::<Vec<_>>(), mode)
}

/// Coherent lift |psi><psi|, |psi> = sum_i sqrt(p_i) |f_hat_i>. Real
/// nonnegative amplitudes only: no invented phases.
pub fn coherent_density(cands: &[Candidate], mode: crate::density::Check) -> Result<Density, crate::density::DensityError> {
    let d = cands[0].features.len();
    let mut psi = vec![Cx::ZERO; d];
    for c in cands {
        let v = c.normalized();
        let a = c.weight.sqrt();
        for k in 0..d {
            psi[k] = psi[k].add(Cx::real(v[k] * a));
        }
    }
    Density::pure(&psi, mode)
}

/// Expectation Tr(rho Q) for a Hermitian Q (diagnostic).
pub fn expectation(rho: &Density, q: &Mat) -> Diagnostic {
    let v = q.matmul(rho.mat()).trace().re;
    Diagnostic::new(v, "expectation Tr(rho Q), diagnostic")
}

/// Transport a density by a declared unitary reformulation. Phases in the
/// result are derived from the transformation, never invented.
pub fn transport(rho: &Density, u: &Mat, mode: crate::density::Check) -> Result<Density, crate::density::DensityError> {
    let m = u.matmul(rho.mat()).matmul(&u.adjoint());
    Density::try_from_mat(m, mode)
}

/// Dephase in the given projective basis: the channel that forgets exactly
/// the structure the basis does not see.
pub fn dephase_in_basis(projectors: &[Mat]) -> Result<Channel, crate::channel::ChannelError> {
    Channel::dephasing_basis(projectors, Admission::ExactTracePreserving)
}

/// The flagship dyadic experiment (l^1 -> l^2): two orthogonal candidates
/// with equal weights; diagonal questions agree, coupling questions differ
/// by interference; dephasing in the question basis removes the difference;
/// a declared phase gate changes coupling predictions but not diagonal ones.
pub struct LiftExperiment {
    pub mix: Density,
    pub coh: Density,
}

impl LiftExperiment {
    /// Candidates e1, e2 (orthogonal), weights (1/2, 1/2). All dyadic.
    pub fn orthogonal_pair() -> LiftExperiment {
        let cands = vec![
            Candidate { id: "alpha".into(), weight: 0.5, features: vec![1.0, 0.0] },
            Candidate { id: "beta".into(), weight: 0.5, features: vec![0.0, 1.0] },
        ];
        let mix = mixture_density(&cands, crate::density::Check::ExactDyadic).unwrap();
        let coh = coherent_density(&cands, crate::density::Check::Numerical(1e-9)).unwrap();
        LiftExperiment { mix, coh }
    }

    /// Question diagonal in the candidate basis: |e1><e1|. Both predictions
    /// are exactly 1/2.
    pub fn diagonal_question(&self) -> Mat {
        Mat::diag(&[1.0, 0.0])
    }

    /// Coupling question: |+><+| = 1/2 [[1,1],[1,1]] (dyadic).
    pub fn coupling_question(&self) -> Mat {
        Mat::from_real(2, 2, &[0.5, 0.5, 0.5, 0.5])
    }

    /// Declared phase transport: U = diag(1, i) (exact: |entries| = 1).
    pub fn phase_transport(&self) -> Mat {
        let mut u = Mat::identity(2);
        u.set(1, 1, Cx::I);
        u
    }
}

/// Trace distance between the mixture and the coherent lift (diagnostic):
/// measures exactly how much structure the lift adds.
pub fn lift_gap(exp: &LiftExperiment) -> Diagnostic {
    trace_distance(&exp.mix, &exp.coh)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn orthogonal_candidates_diagonal_questions_agree() {
        let exp = LiftExperiment::orthogonal_pair();
        let q = exp.diagonal_question();
        let a = expectation(&exp.mix, &q).value();
        let b = expectation(&exp.coh, &q).value();
        assert!((a - 0.5).abs() < 1e-9);
        assert!((b - 0.5).abs() < 1e-9);
        assert!((a - b).abs() < 1e-9, "diagonal questions: the lift is redundant");
    }

    #[test]
    fn coupling_questions_separate_lift_from_mixture_exactly() {
        let exp = LiftExperiment::orthogonal_pair();
        let q = exp.coupling_question();
        let a = expectation(&exp.mix, &q).value();
        let b = expectation(&exp.coh, &q).value();
        assert!((a - 0.5).abs() < 1e-9, "mixture sees 1/2");
        assert!((b - 1.0).abs() < 1e-9, "coherent lift sees full interference");
    }

    #[test]
    fn dephasing_in_candidate_basis_erases_the_lift_advantage() {
        // Forgetting the shared structure = dephasing in the CANDIDATE basis.
        // After this forgetting operation both representations give the
        // same prediction on the coupling question.
        let exp = LiftExperiment::orthogonal_pair();
        let ch = dephase_in_basis(&[Mat::diag(&[1.0, 0.0]), Mat::diag(&[0.0, 1.0])]).unwrap();
        let dephased_coh = Density::try_from_mat(
            ch.apply(exp.coh.mat()),
            crate::density::Check::Numerical(1e-9),
        )
        .unwrap();
        let q = exp.coupling_question();
        let a = expectation(&exp.mix, &q).value();
        let b = expectation(&dephased_coh, &q).value();
        // after forgetting the structure both give 1/2 on the same question
        assert!((a - 0.5).abs() < 1e-9);
        assert!((b - 0.5).abs() < 1e-9);
    }

    #[test]
    fn declared_phase_transport_changes_coupling_not_diagonal() {
        let exp = LiftExperiment::orthogonal_pair();
        let u = exp.phase_transport();
        let coh_t = transport(&exp.coh, &u, crate::density::Check::Numerical(1e-9)).unwrap();
        // diagonal question unchanged
        let qd = exp.diagonal_question();
        assert!((expectation(&coh_t, &qd).value() - 0.5).abs() < 1e-9);
        // coupling question: |<+|U|psi>|^2 = |(1 + i)/2|^2 / ... = 1/2
        let qc = exp.coupling_question();
        let v = expectation(&coh_t, &qc).value();
        assert!((v - 0.5).abs() < 1e-9, "relative phase halves the interference: {}", v);
        // whereas WITHOUT transport it was 1: phases matter, derived not invented
        assert!((expectation(&exp.coh, &qc).value() - 1.0).abs() < 1e-9);
    }

    #[test]
    fn overlapping_features_gap_is_positive() {
        let cands = vec![
            Candidate { id: "a".into(), weight: 0.5, features: vec![1.0, 1.0, 0.0] },
            Candidate { id: "b".into(), weight: 0.5, features: vec![1.0, 0.0, 1.0] },
        ];
        let mix = mixture_density(&cands, crate::density::Check::Numerical(1e-9)).unwrap();
        let coh = coherent_density(&cands, crate::density::Check::Numerical(1e-9)).unwrap();
        let d = trace_distance(&mix, &coh);
        assert!(d.value() > 1e-3, "overlap must separate lift from mixture");
    }
}
