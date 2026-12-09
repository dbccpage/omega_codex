//! Cross-check + injection tests. The headline test is that the Rust harness,
//! running on the shared kernel `omega_wdp::primitives`, reproduces the
//! committed Python receipt byte-for-byte. The rest seed the defects the
//! harness exists to catch and confirm the refusal fires.

use alpha_engine::candidates::{min_responses, Bounds, Measure};
use alpha_engine::claim_gate::{assess, ClaimRequest};
use alpha_engine::engine::{
    apply_authorized, attach_branches, evaluate, genesis_l_node, License,
};
use alpha_engine::grades::{supports, Grade};
use omega_wdp::primitives::candidate::Item;
use omega_wdp::primitives::mark::{Mark, Pair};
use omega_wdp::primitives::separability::{collapsed_pairs, separable};
use alpha_engine::receipt::demonstration;
use alpha_engine::PYTHON_RECEIPT;

#[test]
fn rust_receipt_matches_python_byte_for_byte() {
    // Compare in LF space: the committed file is CRLF on disk (Windows-authored)
    // and verify.py itself compares after read_text normalizes CRLF->LF. The
    // AE-INDEP claim is value/byte equality of the content, not of platform EOLs.
    let rust = demonstration().expect("demonstration builds").to_python_json();
    let python = PYTHON_RECEIPT.replace("\r\n", "\n");
    assert_eq!(
        rust, python,
        "Rust receipt must match src/receipts/alpha_engine_receipt.json (LF-normalized)"
    );
}

#[test]
fn reading_l_genesis_has_one_collapsed_pair() {
    let node = genesis_l_node();
    assert_eq!(collapsed_pairs(&node.regime), vec![Pair::of(0, 1)]);
}

#[test]
fn mu1_retains_two_classes_mu2_one() {
    let node = genesis_l_node();
    let bounds = Bounds { max_arity: 2 };
    let mu1 = evaluate(&node, Measure::Mu1, bounds).unwrap();
    let mu2 = evaluate(&node, Measure::Mu2, bounds).unwrap();
    assert_eq!(mu1.eval_result.unwrap().classes.len(), 2);
    assert_eq!(mu2.eval_result.unwrap().classes.len(), 1);
}

#[test]
fn unauthorized_apply_is_none() {
    let node = genesis_l_node();
    let bounds = Bounds { max_arity: 2 };
    let branched = attach_branches(&evaluate(&node, Measure::Mu1, bounds).unwrap()).unwrap();
    let child = &branched.children[0];
    let denied = apply_authorized(
        child,
        &License {
            granted: false,
            granter: "test".into(),
            scope: "unary".into(),
            target_class: 0,
        },
    );
    assert!(denied.is_none(), "a denied license must not apply");
}

#[test]
fn negative_target_class_is_refused() {
    let node = genesis_l_node();
    let bounds = Bounds { max_arity: 2 };
    let branched = attach_branches(&evaluate(&node, Measure::Mu1, bounds).unwrap()).unwrap();
    let child = &branched.children[0];
    let refused = apply_authorized(
        child,
        &License {
            granted: true,
            granter: "test".into(),
            scope: "unary".into(),
            target_class: -1,
        },
    );
    assert!(refused.is_none(), "target_class < 0 is a refusal");
}

#[test]
fn licensed_unary_separates_and_replays() {
    let node = genesis_l_node();
    let bounds = Bounds { max_arity: 2 };
    let branched = attach_branches(&evaluate(&node, Measure::Mu2, bounds).unwrap()).unwrap();
    let child = &branched.children[0];
    let granted = apply_authorized(
        child,
        &License {
            granted: true,
            granter: "test".into(),
            scope: "unary".into(),
            target_class: 0,
        },
    )
    .expect("license grants");
    assert!(separable(&granted.regime, Mark(0), Mark(1)));
    assert!(granted.certified());
}

#[test]
fn forged_or_missing_evaluation_is_refused() {
    let node = genesis_l_node();
    let bounds = Bounds { max_arity: 2 };
    let branched = attach_branches(&evaluate(&node, Measure::Mu1, bounds).unwrap()).unwrap();
    let child = &branched.children[0];
    let license = License {
        granted: true,
        granter: "test".into(),
        scope: "unary".into(),
        target_class: 0,
    };
    assert!(
        apply_authorized(child, &license).is_some(),
        "the honest evaluation applies"
    );
    let mut forged = child.clone();
    let er = forged.eval_result.as_mut().unwrap();
    let extra = er.classes[0].clone();
    er.classes.push(extra);
    assert!(
        apply_authorized(&forged, &license).is_none(),
        "an edited evaluation is refused"
    );
    let mut unevaluated = child.clone();
    unevaluated.eval_result = None;
    assert!(
        apply_authorized(&unevaluated, &license).is_none(),
        "no evaluation, no apply"
    );
    let blank = License {
        granter: "  ".into(),
        ..license.clone()
    };
    assert!(
        apply_authorized(child, &blank).is_none(),
        "a blank granter is refused"
    );
    let beyond = License {
        target_class: 99,
        ..license
    };
    assert!(
        apply_authorized(child, &beyond).is_none(),
        "target_class beyond the classes"
    );
}

#[test]
fn cosmic_claim_is_refused() {
    let a = assess(&ClaimRequest::AllRealityDerived);
    assert_eq!(a.status, "REFUSED");
}

#[test]
fn false_integer_equality_is_refused_true_is_certified() {
    let f = assess(&ClaimRequest::IntegerPairEquality { left: Some(1), right: Some(2) });
    let t = assess(&ClaimRequest::IntegerPairEquality { left: Some(2), right: Some(2) });
    assert_eq!(f.status, "REFUSED");
    assert_eq!(t.status, "CERTIFIED");
}

#[test]
fn out_of_grammar_delta_is_not_a_minimum() {
    // An arity-3 mark is outside the declared bound-2 grammar: never enumerated.
    let node = genesis_l_node();
    let bounds = Bounds { max_arity: 2 };
    let minima = min_responses(&node.regime, Pair::of(0, 1), Measure::Mu2, bounds).unwrap();
    let ternary = vec![Item::NewForm(3), Item::NewInst(node.regime.n_forms(), vec![Mark(0); 3])];
    assert!(!minima.iter().any(|d| d == &ternary));
}

#[test]
fn grade_inflation_is_rejected() {
    assert!(!supports(Grade::Representation, Grade::Derivation));
    assert!(supports(Grade::Derivation, Grade::Derivation));
}
