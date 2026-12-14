//! The quantum mechanics of prompts: order diagnostics with classical
//! explanatory models tested first.
//!
//! A *question operation* is a non-selective (Lueders) projective measurement
//! channel E_Q(rho) = sum_i P_i rho P_i: "ask question Q and fold the answer
//! back into the representation". Two questions A and B generally do not
//! commute; the order diagnostic is
//!
//! `   Delta_AB(rho) = 1/2 || E_A E_B (rho) - E_B E_A (rho) ||_1.`
//!
//! Negative result recovered here (dim 2): two dephasing questions in
//! mutually unbiased bases compose to the *same* depolarizing channel in
//! both orders, so Delta = 0 for every state: single-qubit order effects
//! between projective questions in MUBs are invisible at the channel level.
//! Visible order sensitivity requires dim >= 3 with partial basis overlap
//! (tested numerically) or non-unital operations.
//!
//! Classical models first (the ABK discipline):
//! * A *set-only* model predicts the same joint answer distribution for both
//!   orders. `set_model_explains` checks this exactly (l^1 distance between
//!   the two joint distributions against a noise floor). If it fails, an
//!   order-dependent structure is present — which does NOT establish
//!   "quantum contextuality" of any LLM: order-dependent classical causal
//!   models remain possible and are recorded as obligations.
//! * `delta_under_noise` separates the order signature from unstructured
//!   stochastic variation (depolarizing noise).

use crate::authority::Diagnostic;
use crate::channel::{Admission, Channel};
use crate::linalg::{trace_norm, Mat};
use crate::numeric::Cx;

/// A projective question: a complete orthogonal projector basis.
#[derive(Clone, Debug)]
pub struct ProjectiveQuestion {
    pub id: String,
    pub projectors: Vec<Mat>,
}

impl ProjectiveQuestion {
    /// The non-selective measurement channel (ask and fold the answer in).
    /// Exact admission for dyadic projectors.
    pub fn channel(&self, admission: Admission) -> Result<Channel, crate::channel::ChannelError> {
        Channel::dephasing_basis(&self.projectors, admission)
    }
}

/// Order divergence Delta_AB(rho) (diagnostic).
pub fn order_divergence(qa: &Channel, qb: &Channel, rho: &Mat) -> Diagnostic {
    let ab = qa.apply(&qb.apply(rho));
    let ba = qb.apply(&qa.apply(rho));
    let d = trace_norm(&ab.sub(&ba)) * 0.5;
    Diagnostic::new(d, "order divergence Delta_AB, diagnostic")
}

/// Delta_AB under depolarizing noise applied before each question
/// (separates order structure from unstructured stochastic variation).
pub fn delta_under_noise(qa: &Channel, qb: &Channel, rho: &Mat, p: f64) -> Diagnostic {
    let noise = Channel::depolarizing(rho.rows, p).expect("depolarizing construction");
    let ab = qa.apply(&noise.apply(&qb.apply(&noise.apply(rho))));
    let ba = qb.apply(&noise.apply(&qa.apply(&noise.apply(rho))));
    let d = trace_norm(&ab.sub(&ba)) * 0.5;
    Diagnostic::new(
        d,
        "order divergence under depolarizing noise, diagnostic",
    )
}

/// Set-only classical model check: the order-insensitive explanation
/// predicts identical joint distributions for both orders. Exact for dyadic
/// distributions.
pub fn set_model_explains(joint_order1: &[f64], joint_order2: &[f64], floor: f64) -> bool {
    assert_eq!(joint_order1.len(), joint_order2.len());
    let l1: f64 = joint_order1
        .iter()
        .zip(joint_order2)
        .map(|(a, b)| (a - b).abs())
        .sum();
    l1 <= floor
}

/// l^1 distance between two joint distributions (exact for dyadic data).
pub fn joint_l1_distance(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| (x - y).abs()).sum()
}

// ---------------------------------------------------------------------------
// Recovered question fixtures
// ---------------------------------------------------------------------------

/// Z-basis question on one qubit (dyadic, exact).
pub fn qubit_z_question() -> ProjectiveQuestion {
    ProjectiveQuestion {
        id: "ask-commit".into(),
        projectors: vec![Mat::diag(&[1.0, 0.0]), Mat::diag(&[0.0, 1.0])],
    }
}

/// X-basis (mutually unbiased) question on one qubit. Projectors have
/// dyadic 1/2 entries, exact.
pub fn qubit_x_question() -> ProjectiveQuestion {
    ProjectiveQuestion {
        id: "ask-alternative".into(),
        projectors: vec![
            Mat::from_real(2, 2, &[0.5, 0.5, 0.5, 0.5]),
            Mat::from_real(2, 2, &[0.5, -0.5, -0.5, 0.5]),
        ],
    }
}

/// A 3-dimensional question with partial overlap: basis
/// b1 = (3 e1 + 4 e2)/5, b2 = (-4 e1 + 3 e2)/5, b3 = e3. NOT mutually
/// unbiased with the computational basis; numerical admission.
pub fn trinion_question() -> ProjectiveQuestion {
    let b1 = [3.0 / 5.0, 4.0 / 5.0, 0.0];
    let b2 = [-4.0 / 5.0, 3.0 / 5.0, 0.0];
    let b3 = [0.0, 0.0, 1.0];
    let proj = |v: &[f64]| -> Mat {
        let n = (v[0] * v[0] + v[1] * v[1] + v[2] * v[2]).sqrt();
        let psi: Vec<Cx> = v.iter().map(|&x| Cx::real(x / n)).collect();
        crate::linalg::rank1_projector(&psi)
    };
    ProjectiveQuestion {
        id: "ask-partial-overlap".into(),
        projectors: vec![proj(&b1), proj(&b2), proj(&b3)],
    }
}

/// Computational-basis question on 3 dimensions (dyadic, exact).
pub fn trinion_z_question() -> ProjectiveQuestion {
    ProjectiveQuestion {
        id: "ask-standard".into(),
        projectors: vec![
            Mat::diag(&[1.0, 0.0, 0.0]),
            Mat::diag(&[0.0, 1.0, 0.0]),
            Mat::diag(&[0.0, 0.0, 1.0]),
        ],
    }
}

/// Amplitude damping (non-unital "commit to an answer" operation),
/// gamma = 3/4: K0 = diag(1, 1/2), K1 = [[0, sqrt(3)/2], [0, 0]].
/// TP residual is bitwise zero (1/4 + 3/4 = 1 exactly).
pub fn amplitude_damping_channel() -> Channel {
    let k0 = Mat::diag(&[1.0, 0.25f64.sqrt()]);
    let mut k1 = Mat::zeros(2, 2);
    k1.set(0, 1, Cx::real(0.75f64.sqrt()));
    Channel::try_new(
        vec![k0, k1],
        Admission::Numerical { tol: 1e-12, note: "amplitude damping gamma=3/4 (non-unital)" },
    )
    .unwrap()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn qubit_mub_questions_have_zero_order_divergence_exact() {
        // Negative result: MUB dephasing questions on a qubit commute at the
        // channel level (both compositions equal depolarization on the
        // Bloch sphere). Verified exactly on dyadic states.
        let qa = qubit_z_question()
            .channel(Admission::ExactTracePreserving)
            .unwrap();
        let qb = qubit_x_question()
            .channel(Admission::ExactTracePreserving)
            .unwrap();
        let states = vec![
            Mat::diag(&[1.0, 0.0]),
            Mat::diag(&[0.0, 1.0]),
            Mat::from_real(2, 2, &[0.5, 0.5, 0.5, 0.5]),
            Mat::diag(&[0.25, 0.75]),
        ];
        for rho in &states {
            let d = order_divergence(&qa, &qb, rho);
            assert!(
                d.value() < 1e-12,
                "MUB qubit questions must commute at channel level, got {}",
                d.value()
            );
        }
    }

    #[test]
    fn partial_overlap_questions_have_positive_order_divergence() {
        let qa = trinion_z_question()
            .channel(Admission::ExactTracePreserving)
            .unwrap();
        let qb = trinion_question()
            .channel(Admission::Numerical { tol: 1e-10, note: "3-5-4 rotated basis" })
            .unwrap();
        let rho = Mat::diag(&[1.0, 0.0, 0.0]);
        let d = order_divergence(&qa, &qb, &rho);
        assert!(d.value() > 0.05, "partial overlap must give order effect, got {}", d.value());
    }

    #[test]
    fn non_unital_questions_have_positive_order_divergence() {
        // amplitude damping (non-unital) vs X-basis dephasing: these do not
        // commute. (Z-basis dephasing DOES commute with amplitude damping:
        // recorded as a negative result.)
        let damp = amplitude_damping_channel();
        let dex = qubit_x_question()
            .channel(Admission::ExactTracePreserving)
            .unwrap();
        let rho = Mat::from_real(2, 2, &[0.5, 0.5, 0.5, 0.5]);
        let d1 = order_divergence(&damp, &dex, &rho);
        let d2 = order_divergence(&dex, &damp, &rho);
        assert!(d1.value() > 1e-3, "damping-then-X-dephasing differs, got {}", d1.value());
        assert!(d2.value() > 1e-3, "X-dephasing-then-damping differs, got {}", d2.value());
    }

    #[test]
    fn z_dephasing_commutes_with_amplitude_damping_negative_result() {
        let damp = amplitude_damping_channel();
        let deph = qubit_z_question()
            .channel(Admission::ExactTracePreserving)
            .unwrap();
        let rho = Mat::from_real(2, 2, &[0.5, 0.5, 0.5, 0.5]);
        let d = order_divergence(&damp, &deph, &rho);
        assert!(d.value() < 1e-12, "negative result: they commute, got {}", d.value());
    }

    #[test]
    fn order_signature_survives_moderate_noise() {
        let qa = trinion_z_question()
            .channel(Admission::ExactTracePreserving)
            .unwrap();
        let qb = trinion_question()
            .channel(Admission::Numerical { tol: 1e-10, note: "rotated basis" })
            .unwrap();
        let rho = Mat::diag(&[1.0, 0.0, 0.0]);
        let clean = order_divergence(&qa, &qb, &rho).value();
        let noisy = delta_under_noise(&qa, &qb, &rho, 0.3).value();
        assert!(clean > 0.05);
        assert!(noisy > 0.02, "signature must survive p=0.3 noise, got {}", noisy);
        assert!(noisy < clean);
    }

    #[test]
    fn set_model_check_is_exact_for_dyadic_joints() {
        let p1 = vec![0.5, 0.25, 0.25, 0.0];
        let p2 = vec![0.25, 0.25, 0.5, 0.0];
        assert!(!set_model_explains(&p1, &p2, 0.01));
        assert!(set_model_explains(&p1, &p1, 0.01));
        assert!((joint_l1_distance(&p1, &p2) - 0.5).abs() < 1e-12);
    }
}
