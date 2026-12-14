//! Epistemic fibre bundles and holonomy classification.
//!
//! A *context* carries a finite-dimensional Hilbert space of presentations.
//! A *transition* between contexts is either a unitary (a reversible
//! reformulation with declared identifications) or a general channel (a
//! possibly irreversible translation, e.g. forgetting).
//!
//! A closed reformulation path gamma yields a composed transformation. We
//! classify the loop WITHOUT calling every residual "curvature":
//!
//! * `Trivial`          — U_gamma = I (or the loop acts as identity).
//! * `GlobalPhaseInvisible` — U_gamma = e^{i theta} I: the density is exactly
//!   invariant; nothing epistemic happened even though the "state vector"
//!   changed.
//! * `Rotational`       — unitary loop with visible action: spectrum
//!   preserved, state changed. Recoverable by inverting the loop.
//! * `IrreversibleLoss` — channel loop whose spectrum changed (e.g.
//!   purity dropped): no unitary realignment can restore the state. This is
//!   accumulated semantic distortion / forgotten distinctions.
//!
//! The `attribution` field records whether the residual comes from transport
//! along a genuinely cyclic path or from a mismatched *identification* on a
//! retrace (the reformulation "came back" using a different fibre
//! identification than it left with).

use crate::authority::Diagnostic;
use crate::channel::{Admission, Channel};
use crate::linalg::{hermitian_eigenvalues, trace_norm, Mat};

#[derive(Clone, Debug)]
pub struct Context {
    pub id: String,
    pub dim: usize,
    pub basis: Vec<String>,
}

#[derive(Clone, Debug)]
pub enum Transition {
    /// A reversible reformulation. Admission must be exact for the dyadic
    /// fixtures (signed permutation unitaries) and numerical otherwise.
    Unitary { u: Mat, admission: Admission },
    /// A general (possibly irreversible) translation.
    Channel(Channel),
}

impl Transition {
    fn apply(&self, rho: &Mat) -> Mat {
        match self {
            Transition::Unitary { u, .. } => u.matmul(rho).matmul(&u.adjoint()),
            Transition::Channel(ch) => ch.apply(rho),
        }
    }

    fn is_unitary(&self) -> bool {
        matches!(self, Transition::Unitary { .. })
    }

    fn unitary_product(&self, acc: Option<Mat>) -> Option<Mat> {
        match self {
            Transition::Unitary { u, .. } => Some(match acc {
                None => u.clone(),
                Some(a) => u.matmul(&a),
            }),
            Transition::Channel(_) => None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Edge {
    pub from: usize,
    pub to: usize,
    pub map: Transition,
    /// Where this edge's residual is attributed: "transport" for genuinely
    /// cyclic reformulation paths, "identification" for a retrace whose
    /// declared inverse does not invert the outbound map.
    pub attribution: &'static str,
}

#[derive(Clone, Debug)]
pub struct EpistemicBundle {
    pub contexts: Vec<Context>,
    pub edges: Vec<Edge>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HolonomyClass {
    Trivial,
    GlobalPhaseInvisible,
    Rotational,
    IrreversibleLoss,
}

impl HolonomyClass {
    pub fn describe(&self) -> &'static str {
        match self {
            HolonomyClass::Trivial => "trivial loop (identity transport)",
            HolonomyClass::GlobalPhaseInvisible => {
                "global phase only: invisible at density level; no epistemic change"
            }
            HolonomyClass::Rotational => {
                "unitary rotation: spectrum preserved, state changed; recoverable"
            }
            HolonomyClass::IrreversibleLoss => {
                "irreversible loss: spectrum changed; no unitary realignment restores the state"
            }
        }
    }
}

#[derive(Clone, Debug)]
pub struct LoopReport {
    pub path: Vec<usize>,
    pub class: HolonomyClass,
    pub residual: Diagnostic,
    pub spectrum_before: Vec<f64>,
    pub spectrum_after: Vec<f64>,
    pub attribution: String,
    pub note: String,
}

fn spectra_close(a: &[f64], b: &[f64], tol: f64) -> bool {
    if a.len() != b.len() {
        return false;
    }
    a.iter().zip(b).all(|(x, y)| (x - y).abs() <= tol)
}

fn is_scalar_phase(u: &Mat, tol: f64) -> bool {
    // u = e^{i theta} I: diagonal, all diagonal entries equal up to a common
    // unit-modulus scalar.
    let n = u.rows;
    for i in 0..n {
        for j in 0..n {
            if i != j && u.get(i, j).abs() > tol {
                return false;
            }
        }
    }
    let first = u.get(0, 0);
    if (first.abs() - 1.0).abs() > tol {
        return false;
    }
    for i in 1..n {
        let d = u.get(i, i);
        let ratio = d.mul(first.conj());
        if (ratio.re - 1.0).abs() > tol || ratio.im.abs() > tol {
            return false;
        }
    }
    true
}

/// Run a closed reformulation path (context indices; the last context must
/// equal the first) and classify the holonomy.
pub fn run_loop(bundle: &EpistemicBundle, path: &[usize], rho: &Mat) -> LoopReport {
    assert!(!path.is_empty());
    assert_eq!(path.first(), path.last(), "path must be closed");
    let dim = bundle.contexts[path[0]].dim;
    assert_eq!(rho.rows, dim);
    let mut sigma = rho.clone();
    let mut all_unitary = true;
    let mut u_product: Option<Mat> = None;
    let mut attribution = "transport".to_string();
    for w in 0..path.len() - 1 {
        let from = path[w];
        let to = path[w + 1];
        let edge = bundle
            .edges
            .iter()
            .find(|e| e.from == from && e.to == to)
            .unwrap_or_else(|| panic!("no edge {} -> {}", from, to));
        sigma = edge.map.apply(&sigma);
        u_product = edge.map.unitary_product(u_product);
        if !edge.map.is_unitary() {
            all_unitary = false;
        }
        if edge.attribution == "identification" {
            attribution = "identification (retrace with mismatched fibre identification)".to_string();
        }
    }
    let residual = trace_norm(&sigma.sub(rho)) * 0.5;
    let spec_before = hermitian_eigenvalues(rho);
    let spec_after = hermitian_eigenvalues(&sigma);
    let tol = 1e-9;
    let (class, note) = if all_unitary {
        let u = u_product.expect("unitary loop must produce a product");
        if residual < tol {
            if is_scalar_phase(&u, tol) {
                (HolonomyClass::GlobalPhaseInvisible, "U_gamma = e^{i theta} I: density exactly invariant".to_string())
            } else {
                (HolonomyClass::Trivial, "U_gamma acts as identity on the epistemic state".to_string())
            }
        } else if is_scalar_phase(&u, tol) {
            // scalar phase but residual > tol should not happen for Hermitian rho
            (HolonomyClass::Rotational, "scalar unitary with visible residual (unexpected)".to_string())
        } else {
            (HolonomyClass::Rotational, format!("U_gamma is a nontrivial rotation; spectrum preserved: {}", spectra_close(&spec_before, &spec_after, tol)))
        }
    } else if spectra_close(&spec_before, &spec_after, tol) {
        (HolonomyClass::Rotational, "channel loop with spectrum preserved: recoverable in principle".to_string())
    } else {
        (HolonomyClass::IrreversibleLoss, format!("spectrum {} -> {}: information lost under the loop", fmt_spec(&spec_before), fmt_spec(&spec_after)))
    };
    LoopReport {
        path: path.to_vec(),
        class,
        residual: Diagnostic::new(residual, "holonomy residual 1/2||E_gamma(rho) - rho||_1, diagnostic"),
        spectrum_before: spec_before,
        spectrum_after: spec_after,
        attribution,
        note,
    }
}

fn fmt_spec(s: &[f64]) -> String {
    format!(
        "[{}]",
        s.iter().map(|v| format!("{:.4}", v)).collect::<Vec<_>>().join(", ")
    )
}

// ---------------------------------------------------------------------------
// Recovered example bundles
// ---------------------------------------------------------------------------

/// Three rotations of the 2-dim presentation plane compose to a nontrivial
/// rotation: genuine transport holonomy. All matrices dyadic (0, +/-1).
pub fn rotation_loop_bundle() -> EpistemicBundle {
    let ctx = |id: &str| Context {
        id: id.to_string(),
        dim: 2,
        basis: vec!["presentation-A".into(), "presentation-B".into()],
    };
    // 90-degree rotation, dyadic
    let rot = Mat::from_real(2, 2, &[0.0, -1.0, 1.0, 0.0]);
    let u_edge = |from: usize, to: usize| Edge {
        from,
        to,
        map: Transition::Unitary {
            u: rot.clone(),
            admission: Admission::ExactTracePreserving,
        },
        attribution: "transport",
    };
    EpistemicBundle {
        contexts: vec![ctx("A"), ctx("B"), ctx("C")],
        edges: vec![u_edge(0, 1), u_edge(1, 2), u_edge(2, 0)],
    }
}

/// A loop whose only effect is a global phase e^{i pi/2}: the density is
/// exactly invariant. We do not report curvature from a pure phase.
pub fn global_phase_loop_bundle() -> EpistemicBundle {
    let ctx = |id: &str| Context {
        id: id.to_string(),
        dim: 2,
        basis: vec!["thesis".into(), "antithesis".into()],
    };
    // U = diag(i, i)
    let mut u = Mat::identity(2);
    u.set(0, 0, crate::numeric::Cx::I);
    u.set(1, 1, crate::numeric::Cx::I);
    EpistemicBundle {
        contexts: vec![ctx("A")],
        edges: vec![Edge {
            from: 0,
            to: 0,
            map: Transition::Unitary {
                u,
                admission: Admission::ExactTracePreserving,
            },
            attribution: "transport",
        }],
    }
}

/// A loop that forgets: dephasing in the computational basis, then a unitary
/// return. The spectrum flattens: irreversible loss.
pub fn forgetting_loop_bundle() -> EpistemicBundle {
    let ctx = |id: &str| Context {
        id: id.to_string(),
        dim: 2,
        basis: vec!["sharp".into(), "blurred".into()],
    };
    let deph = Channel::dephasing_basis(
        &[Mat::diag(&[1.0, 0.0]), Mat::diag(&[0.0, 1.0])],
        Admission::ExactTracePreserving,
    )
    .unwrap();
    EpistemicBundle {
        contexts: vec![ctx("A"), ctx("B")],
        edges: vec![
            Edge {
                from: 0,
                to: 1,
                map: Transition::Channel(deph),
                attribution: "transport",
            },
            Edge {
                from: 1,
                to: 0,
                map: Transition::Unitary {
                    u: Mat::identity(2),
                    admission: Admission::ExactTracePreserving,
                },
                attribution: "transport",
            },
        ],
    }
}

/// A retrace whose return identification is a bit flip (X): the residual is
/// attributable to the *identification choice*, not transport curvature.
pub fn identification_twist_bundle() -> EpistemicBundle {
    let ctx = |id: &str| Context {
        id: id.to_string(),
        dim: 2,
        basis: vec!["left-reading".into(), "right-reading".into()],
    };
    EpistemicBundle {
        contexts: vec![ctx("A"), ctx("B")],
        edges: vec![
            Edge {
                from: 0,
                to: 1,
                map: Transition::Unitary {
                    u: Mat::identity(2),
                    admission: Admission::ExactTracePreserving,
                },
                attribution: "transport",
            },
            Edge {
                from: 1,
                to: 0,
                map: Transition::Unitary {
                    u: Mat::from_real(2, 2, &[0.0, 1.0, 1.0, 0.0]),
                    admission: Admission::ExactTracePreserving,
                },
                attribution: "identification",
            },
        ],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn e1_density() -> Mat {
        Mat::diag(&[1.0, 0.0])
    }

    fn plus_density() -> Mat {
        Mat::from_real(2, 2, &[0.5, 0.5, 0.5, 0.5])
    }

    #[test]
    fn rotation_loop_has_visible_holonomy_exact() {
        let b = rotation_loop_bundle();
        let rep = run_loop(&b, &[0, 1, 2, 0], &e1_density());
        assert_eq!(rep.class, HolonomyClass::Rotational);
        // 3 x 90-degree rotations send |e1> to -|e2>; density |e2><e2|.
        // trace distance |e1> vs |e2> = 1 exactly.
        assert_eq!(rep.residual.value(), 1.0);
        assert!(spectra_close(&rep.spectrum_before, &rep.spectrum_after, 1e-12));
        assert_eq!(rep.attribution, "transport");
    }

    #[test]
    fn global_phase_is_invisible() {
        let b = global_phase_loop_bundle();
        let rep = run_loop(&b, &[0, 0], &plus_density());
        assert_eq!(rep.class, HolonomyClass::GlobalPhaseInvisible);
        assert_eq!(rep.residual.value(), 0.0);
    }

    #[test]
    fn forgetting_loop_is_irreversible() {
        let b = forgetting_loop_bundle();
        let rep = run_loop(&b, &[0, 1, 0], &plus_density());
        assert_eq!(rep.class, HolonomyClass::IrreversibleLoss);
        // |+> -> diag(1/2, 1/2): residual = 1/2 exactly, spectrum (1,0)->(1/2,1/2)
        assert_eq!(rep.residual.value(), 0.5);
        assert!((rep.spectrum_after[0] - 0.5).abs() < 1e-9);
    }

    #[test]
    fn identification_twist_is_attributed_to_identification() {
        let b = identification_twist_bundle();
        let rep = run_loop(&b, &[0, 1, 0], &e1_density());
        assert_eq!(rep.class, HolonomyClass::Rotational);
        assert_eq!(rep.residual.value(), 1.0);
        assert!(rep.attribution.starts_with("identification"));
    }
}
