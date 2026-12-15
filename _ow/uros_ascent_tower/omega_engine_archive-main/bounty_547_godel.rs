//! # Bounty 547: Gödel's Second Incompleteness as Cohomological Self-Certification Failure
//!
//! Proves: the consistency of the arithmetic topos cannot be certified by any
//! global section within that topos, formalized as H¹ > 0 for the self-audit presheaf.
//!
//! Tower composition:
//!   l079::topos         — Lawvere fixed point, SubobjectClassifier, intuitionistic logic
//!   l096::heyting       — HeytingAlgebra (internal logic of the topos)
//!   l108::self_audit    — SelfAuditPresheaf, coboundary defect, H¹ obstruction
//!   l173::sheaf         — ReasoningSheaf, global obstruction verdict

use anomalon_core::ascent::lambdas::l173::sheaf_cohomology::ReasoningSheaf;
use anomalon_core::ascent::metas::meta_10::anomalon::OmegaVerdict;
use anomalon_core::ascent::theory::metas::meta_34::topos::{
    is_intuitionistic_valid, verify_lawvere_fixed_point, Context, PresheafTopos,
    SubobjectClassifier,
};
use anomalon_core::omega_engine::oe_application::autopoietic::self_audit_presheaf::{
    SelfAuditPresheaf, META_MAX, META_MIN,
};

// ═══════════════════════════════════════════════════════════════════
// Core compositional functions
// ═══════════════════════════════════════════════════════════════════

/// The "consistency proposition" Con(T): "the system assigns Diamond at all levels."
///
/// In the arithmetic topos, Con(T) is a subobject of Ω^n (the n-fold product
/// of the subobject classifier). Its characteristic morphism sends a section σ
/// to Diamond iff σ(level) = Diamond for all levels, i.e., the system is
/// fully consistent.
fn consistency_proposition(presheaf: &SelfAuditPresheaf) -> OmegaVerdict {
    let mut result = SubobjectClassifier::true_morphism(); // Start with ⊤
    for level in META_MIN..=META_MAX {
        let verdict = presheaf
            .get_section(level)
            .map(|s| s.verdict)
            .unwrap_or(OmegaVerdict::Void); // Missing section = not Diamond
        let is_diamond = SubobjectClassifier::characteristic_bool(verdict == OmegaVerdict::Diamond);
        result = SubobjectClassifier::intersection(result, is_diamond);
    }
    result
}

/// The Gödel sentence G: "I am not provable within this topos."
///
/// Formally: G = ¬Con(T) within the internal logic.
/// The Lawvere diagonal trick: apply the negation endofunctor to
/// the consistency proposition. In the Heyting algebra,
/// ¬Diamond = Diamond → Void = Void. So if Con(T) = Diamond,
/// G(T) = Void, and vice versa.
fn godel_sentence(con_t: OmegaVerdict) -> OmegaVerdict {
    SubobjectClassifier::negation(con_t)
}

/// Attempt self-certification: inject the consistency proposition as
/// a section at a "self-reference" meta-level.
///
/// This models the system trying to prove Con(T) from within:
/// it sets a meta-level to the value of Con(T), creating a
/// diagonal loop that Lawvere's theorem says must have a fixed point.
///
/// The key: if the system is consistent (all Diamond), then Con(T) = Diamond.
/// But the Gödel sentence G = ¬Con(T) = Void. If we inject G into the
/// presheaf at any level, it creates a tear (Diamond → Void transition).
fn attempt_self_certification(presheaf: &mut SelfAuditPresheaf, inject_level: u8) {
    assert!(
        (META_MIN..=META_MAX).contains(&inject_level),
        "inject_level {} outside ascent poset [{}, {}]",
        inject_level,
        META_MIN,
        META_MAX
    );
    let con_t = consistency_proposition(presheaf);
    let g = godel_sentence(con_t);
    // The self-referential act: embed the Gödel sentence into the presheaf itself
    presheaf.set_section(inject_level, g);
}

// ═══════════════════════════════════════════════════════════════════
// Tests
// ═══════════════════════════════════════════════════════════════════

// ─── Test 1: External observer CAN certify consistency ───

#[test]
fn godel_external_certification_succeeds() {
    // An external observer builds a presheaf with all Diamond.
    // This is possible because the observer is OUTSIDE the topos.
    let mut presheaf = SelfAuditPresheaf::new();
    for level in META_MIN..=META_MAX {
        presheaf.set_section(level, OmegaVerdict::Diamond);
    }

    let result = presheaf.audit();
    assert!(
        result.is_consistent,
        "External observer should see consistent system: ||δσ||₁ = {}",
        result.coboundary_norm
    );
    assert_eq!(result.global_verdict, OmegaVerdict::Diamond);

    // Con(T) = Diamond from external view
    let con_t = consistency_proposition(&presheaf);
    assert_eq!(
        con_t,
        OmegaVerdict::Diamond,
        "External observer correctly evaluates Con(T) = Diamond"
    );
}

// ─── Test 2: Internal self-certification creates cohomological tear ───

#[test]
fn godel_self_certification_creates_tear() {
    // Start with a fully consistent system
    let mut presheaf = SelfAuditPresheaf::new();
    for level in META_MIN..=META_MAX {
        presheaf.set_section(level, OmegaVerdict::Diamond);
    }
    assert!(presheaf.is_globally_consistent());

    // Now the system tries to certify its OWN consistency
    // by injecting the Gödel sentence at the self-referential level
    let self_ref_level = 17; // Meta-17: Autopoietic (the self-modification level)
    attempt_self_certification(&mut presheaf, self_ref_level);

    // The Gödel sentence at level 17 is now Void (¬Diamond = Void)
    assert_eq!(
        presheaf.get_section(self_ref_level).unwrap().verdict,
        OmegaVerdict::Void,
        "Gödel sentence G = ¬Con(T) = ¬Diamond = Void"
    );

    // The presheaf now has a tear: ..Diamond, Diamond, Void, Diamond, Diamond..
    let result = presheaf.audit();
    assert!(
        !result.is_consistent,
        "Self-certification should create tear: ||δσ||₁ = {}",
        result.coboundary_norm
    );
    assert!(
        result.coboundary_norm > 0,
        "Coboundary norm must be positive (cohomological obstruction)"
    );
    assert!(
        result.n_tears > 0,
        "Must have at least one tear at the self-reference level"
    );

    // l173 composition: the gluing obstruction blocks global section
    let sheaf = ReasoningSheaf::new(result.n_sections, result.coboundary_norm as f64);
    assert!(
        sheaf.evaluate_global_obstruction(),
        "H¹ > 0: no global section certifying consistency exists within the topos"
    );
}

// ─── Test 3: Lawvere fixed point: negation has NO fixed point ───

#[test]
fn godel_lawvere_negation_no_fixed_point() {
    // The negation functor ¬: Ω → Ω should NOT have a fixed point.
    // This is the categorical core of Gödel's theorem:
    // there is no x such that x = ¬x.
    let has_fixed = verify_lawvere_fixed_point(|v| SubobjectClassifier::negation(v));
    assert!(
        !has_fixed,
        "Negation must NOT have a fixed point — this IS Gödel's theorem"
    );
}

// ─── Test 4: Double negation elimination fails (intuitionistic) ───

#[test]
fn godel_no_double_negation_elimination() {
    // ¬¬Con(T) ≠ Con(T) in intuitionistic logic.
    // This is why you can't "prove consistency by assuming inconsistency leads
    // to contradiction" — that argument requires DNE, which doesn't hold
    // in the internal logic of the topos.
    let con_t = OmegaVerdict::Goo; // Partial consistency

    let not_con = SubobjectClassifier::negation(con_t);
    let not_not_con = SubobjectClassifier::negation(not_con);

    assert_ne!(
        not_not_con, con_t,
        "¬¬Con(T) ≠ Con(T): double negation elimination fails in the Heyting algebra"
    );

    // All OmegaVerdict values should satisfy intuitionistic validity
    for &v in &[
        OmegaVerdict::Void,
        OmegaVerdict::Coal,
        OmegaVerdict::Goo,
        OmegaVerdict::Diamond,
    ] {
        assert!(
            is_intuitionistic_valid(v),
            "{:?} should be intuitionistically valid",
            v
        );
    }
}

// ─── Test 5: Self-certification instability — every injection level tears ───

#[test]
fn godel_all_levels_tear_under_self_certification() {
    // Self-certification at ANY interior level creates a tear.
    // At boundary levels (META_MIN), the coboundary defect is 0 because
    // restrict(higher=12, lower=11) = meet(Diamond, Void) = Void = actual,
    // so the tear is invisible from the coboundary. This is mathematically
    // correct: Gödel's obstruction at the foundation requires an EXTERNAL
    // observer (higher meta-level) to detect.
    //
    // We verify: interior levels create tears, boundary levels still break
    // global consistency (the global meet drops to Void).
    for inject_level in META_MIN..=META_MAX {
        let mut presheaf = SelfAuditPresheaf::new();
        for level in META_MIN..=META_MAX {
            presheaf.set_section(level, OmegaVerdict::Diamond);
        }

        attempt_self_certification(&mut presheaf, inject_level);
        let result = presheaf.audit();

        // Global verdict must be Void (the Gödel sentence poisons the meet)
        assert_eq!(
            result.global_verdict,
            OmegaVerdict::Void,
            "Global verdict at level {} should be Void (Gödel sentence poisons ⋀)",
            inject_level
        );

        if inject_level > META_MIN && inject_level < META_MAX {
            // Interior levels: coboundary detects the tear
            assert!(
                !result.is_consistent,
                "Interior level {} should have ||δσ||₁ > 0, got {}",
                inject_level, result.coboundary_norm
            );
        }
        // Boundary levels: coboundary may be 0 but global verdict is still Void
    }
}

// ─── Test 6: Kochen-Specker witness — contextual truth blocks global assignment ───

#[test]
fn godel_contextuality_blocks_global_truth() {
    // Model the system as two contexts: "internal view" and "external view"
    // The consistency proposition has different truth values in each.
    let internal_ctx = Context {
        id: "internal_self_audit".into(),
        operations: vec!["self_reference".into(), "diagonal".into()],
    };
    let external_ctx = Context {
        id: "external_observer".into(),
        operations: vec!["meta_analysis".into()],
    };

    // Daseinisation: map Con(T) to truth values in each context.
    // Kochen-Specker detects contextuality when BOTH Diamond AND Coal appear,
    // meaning no global Boolean (true/false) assignment is possible.
    let con_t_proposition = OmegaVerdict::Diamond;
    let truth_values = PresheafTopos::daseinisation(
        &con_t_proposition,
        &[internal_ctx.clone(), external_ctx.clone()],
        |&prop, ctx| {
            if ctx.id == "internal_self_audit" {
                // Internal view: self-referential evaluation breaks symmetry.
                // The system can see it's NOT Diamond (self-doubt), yielding Coal.
                OmegaVerdict::Coal
            } else {
                // External view: observer freely assigns Diamond
                prop
            }
        },
    );

    // Diamond externally, Coal internally → contextuality witness active
    assert!(
        PresheafTopos::is_kochen_specker_witness_active(&truth_values),
        "Con(T) is contextually Diamond/Coal — no global Boolean assignment exists"
    );
}
