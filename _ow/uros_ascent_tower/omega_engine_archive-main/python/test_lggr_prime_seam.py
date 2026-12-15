"""Tests for the LGGR(EPK) -> OE Prime 000/001/002 seam.

Every green reading here is gated on an actual adequacy verdict built from an
actual corpus, because the whole point of the seam is that a green cannot be
produced without one.

Authority: None.
"""

from __future__ import annotations

import sys
from pathlib import Path

import pytest

from omega_epk.adequacy import (
    AdequacyKind,
    CompositionObservation,
    DetectorDeploymentDeclaration,
    StructuralFailure,
    UndeclaredReason,
    evaluate_detector_adequacy,
    observed_corpus_digest,
)
from omega_epk.lggr_overlay import (
    BoundaryOwner,
    ClosureEligibility,
    GRepReading,
    GateSufficiencyStatus,
    GtlaRole,
    Lemma44Witness,
    OrganizationalGate,
    closure_eligibility,
    gate_checklist,
    gate_sufficiency_status,
)
from omega_epk.bound_measurement import (
    BoundEpkMeasurement,
    CorpusMismatchError,
    ProvenanceNotExhibitedError,
    ReceiptHashMismatchError,
)
from omega_epk.prime_seam import (
    CandidateDeclaration,
    LiveRailPrimeAdapter,
    ContinuationEvidence,
    VerifiedDescentReceipt,
    ContinuationBlocker,
    PrimeAdapterUnavailable,
    PrimeBudget,
    PrimeContinuation,
    PrimeContinuationInputs,
    PrimeDeclarationOrder,
    PrimeDeclarationOutcome,
    PrimeIntakeOutcome,
    PublishedPrimeTriadAdapter,
    ReferencePrimePorts,
)
from omega_epk.verdict import (
    DefectInternallyInconsistentError,
    DefectOutOfRangeError,
    EvaluatorProvenance,
    GreenUnsoundReason,
    VerdictKind,
    classify,
)

REPO_ROOT = Path(__file__).resolve().parents[3]
PUBLISHED_PRIME_CODE = (
    REPO_ROOT
    / "omega_engine"
    / "research"
    / "published"
    / "008_engine_runtime"
    / "000_oe_prime_algorithms"
    / "code"
)


# ── fixtures ─────────────────────────────────────────────────────────────────


def corpus(rows):
    return [CompositionObservation(i, e1, e2, eg) for i, e1, e2, eg in rows]


def strong_corpus():
    """Contains an exhibited delta_E == -1 witness and varied evaluators."""
    return corpus(
        [
            ("r0", True, True, False),
            ("r1", False, False, False),
            ("r2", False, True, True),
            ("r3", True, False, False),
        ]
    )


def declaration(epsilon: float = 0.5) -> DetectorDeploymentDeclaration:
    return DetectorDeploymentDeclaration(
        deployment_id="seam-deployment",
        epsilon=epsilon,
        blind_spots=("known blind spot at B",),
    )


def supported_adequacy():
    return evaluate_detector_adequacy(
        strong_corpus(), declaration=declaration(), capacity_value=0.1
    )


# ── adequacy gate ────────────────────────────────────────────────────────────


def test_strong_corpus_reaches_numerically_supported():
    verdict = supported_adequacy()
    assert verdict.kind is AdequacyKind.NumericallySupported, (
        f"fixture must actually be supported or the gate tests prove nothing: "
        f"{verdict.structural_failures}"
    )
    assert verdict.permits_detector_adequate()
    assert verdict.authority_effect == "None"


def test_aligned_validator_family_is_structurally_inadequate():
    # LGGR II §3.1 case 1: E_G is exactly the local product on every row.
    aligned = corpus(
        [
            ("r0", True, True, True),
            ("r1", False, False, False),
            ("r2", False, True, False),
            ("r3", True, False, False),
        ]
    )
    verdict = evaluate_detector_adequacy(
        aligned, declaration=declaration(), capacity_value=0.1
    )
    assert verdict.kind is AdequacyKind.StructuralInadequate
    assert StructuralFailure.GlobalEqualsLocalProduct in verdict.structural_failures
    assert not verdict.permits_detector_adequate()


def test_constant_evaluator_is_structurally_inadequate():
    constant_left = corpus(
        [
            ("r0", True, True, False),
            ("r1", True, False, False),
            ("r2", True, True, True),
            ("r3", True, False, False),
        ]
    )
    verdict = evaluate_detector_adequacy(
        constant_left, declaration=declaration(), capacity_value=0.1
    )
    assert verdict.kind is AdequacyKind.StructuralInadequate
    assert StructuralFailure.EvaluatorConstantLocalLeft in verdict.structural_failures


def test_corpus_with_no_red_witness_is_refused():
    no_ngd = corpus(
        [
            ("r0", False, True, True),
            ("r1", False, False, False),
            ("r2", True, False, True),
            ("r3", False, True, False),
        ]
    )
    verdict = evaluate_detector_adequacy(
        no_ngd, declaration=declaration(), capacity_value=0.1
    )
    assert verdict.kind is AdequacyKind.StructuralInadequate
    assert StructuralFailure.MissingNgdWitness in verdict.structural_failures


def test_missing_declaration_and_missing_evidence_are_distinguished():
    undeclared = evaluate_detector_adequacy(strong_corpus(), declaration=None)
    assert undeclared.kind is AdequacyKind.Undeclared
    assert undeclared.undeclared_reason is UndeclaredReason.DeploymentDeclarationMissing

    no_evidence = evaluate_detector_adequacy(
        strong_corpus(), declaration=declaration(), capacity_value=None
    )
    assert no_evidence.kind is AdequacyKind.Undeclared
    assert no_evidence.undeclared_reason is UndeclaredReason.CapacityEvidenceMissing


def test_blind_spots_must_be_declared():
    bare = DetectorDeploymentDeclaration(deployment_id="d", epsilon=0.5, blind_spots=())
    verdict = evaluate_detector_adequacy(
        strong_corpus(), declaration=bare, capacity_value=0.1
    )
    assert verdict.kind is AdequacyKind.StructuralInadequate
    assert StructuralFailure.MissingBlindSpotDeclaration in verdict.structural_failures


def test_capacity_above_epsilon_is_counterevidence():
    verdict = evaluate_detector_adequacy(
        strong_corpus(), declaration=declaration(epsilon=0.05), capacity_value=0.9
    )
    assert verdict.kind is AdequacyKind.NumericalCounterevidence
    assert not verdict.permits_detector_adequate()


def test_nonfinite_capacity_is_unresolved_not_compared():
    for bad in (float("nan"), float("inf")):
        verdict = evaluate_detector_adequacy(
            strong_corpus(), declaration=declaration(), capacity_value=bad
        )
        assert verdict.kind is AdequacyKind.NumericalUnresolved
        assert not verdict.permits_detector_adequate()


def test_empty_corpus_is_refused():
    verdict = evaluate_detector_adequacy(
        [], declaration=declaration(), capacity_value=0.1
    )
    assert verdict.kind is AdequacyKind.StructuralInadequate
    assert verdict.structural_failures == (StructuralFailure.EmptyCorpus,)


def test_corpus_digest_is_order_independent_and_content_sensitive():
    a = strong_corpus()
    b = list(reversed(a))
    assert observed_corpus_digest(a) == observed_corpus_digest(b)

    changed = list(a)
    changed[0] = CompositionObservation("r0", True, True, True)
    assert observed_corpus_digest(a) != observed_corpus_digest(changed)


# ── §3.1 asymmetry ───────────────────────────────────────────────────────────


def test_local_green_global_red_is_a_sound_detection():
    v = classify(-1, local_product=True, global_pass=False)
    assert v.kind is VerdictKind.Red
    assert v.is_sound_detection()
    assert not v.certifies_closure()
    assert v.evidence_ceiling() == "BoundaryChecked"


def test_zero_defect_without_adequacy_is_oracle_needed():
    v = classify(0, local_product=False, global_pass=False)
    assert v.kind is VerdictKind.GreenOracleNeeded
    assert v.reasons == (GreenUnsoundReason.AdequacyUndeclared,)
    assert v.evidence_ceiling() == "ShapeOnly"


def test_zero_defect_with_supported_adequacy_is_numerically_supported():
    v = classify(
        0, local_product=False, global_pass=False, adequacy=supported_adequacy()
    )
    assert v.kind is VerdictKind.GreenNumericallySupported
    assert not v.certifies_closure()
    assert not v.is_sound_detection()


def test_collapsing_detectors_block_green():
    aligned = evaluate_detector_adequacy(
        corpus(
            [
                ("r0", True, True, True),
                ("r1", False, False, False),
                ("r2", False, True, False),
                ("r3", True, False, False),
            ]
        ),
        declaration=declaration(),
        capacity_value=0.1,
    )
    v = classify(0, local_product=False, global_pass=False, adequacy=aligned)
    assert v.kind is VerdictKind.GreenOracleNeeded
    assert GreenUnsoundReason.AlignedValidatorFamily in v.reasons


def test_oracle_extracted_is_unsound_in_both_directions():
    for delta, lp, gp in ((-1, True, False), (0, False, False)):
        v = classify(
            delta,
            local_product=lp,
            global_pass=gp,
            provenance=EvaluatorProvenance.OracleExtracted,
        )
        assert v.kind is VerdictKind.OracleExtractedUnsound
        assert not v.is_sound_detection()


def test_no_verdict_ever_certifies_closure():
    verdicts = [
        classify(-1, local_product=True, global_pass=False),
        classify(0, local_product=False, global_pass=False),
        classify(
            0, local_product=False, global_pass=False, adequacy=supported_adequacy()
        ),
        classify(1, local_product=False, global_pass=True),
        classify(
            -1,
            local_product=True,
            global_pass=False,
            provenance=EvaluatorProvenance.OracleExtracted,
        ),
    ]
    for v in verdicts:
        assert not v.certifies_closure()
        assert v.authority_effect == "None"


def test_malformed_defects_are_refused():
    with pytest.raises(DefectOutOfRangeError):
        classify(7, local_product=False, global_pass=False)
    with pytest.raises(DefectInternallyInconsistentError):
        classify(0, local_product=True, global_pass=False)
    # Out-of-range is refused even when provenance would short-circuit.
    with pytest.raises(DefectOutOfRangeError):
        classify(
            7,
            local_product=False,
            global_pass=False,
            provenance=EvaluatorProvenance.OracleExtracted,
        )


def test_matches_the_existing_defect_function():
    """The seam must agree with omega_epk.defects on delta_E for every triple."""
    for e1 in (False, True):
        for e2 in (False, True):
            for eg in (False, True):
                obs = CompositionObservation("x", e1, e2, eg)
                v = classify(
                    obs.delta_eval,
                    local_product=obs.local_product,
                    global_pass=obs.global_pass,
                )
                assert v.delta_eval == int(eg) - int(e1 and e2)


# ── LGGR II gates ────────────────────────────────────────────────────────────


def test_lemma_4_4_witness_satisfies_gates_yet_factorization_fails():
    w = Lemma44Witness()
    assert w.weak_g_rep_holds()
    assert w.g_auth and w.g_time
    assert not w.factorization_holds()


def test_gate_conjunction_is_never_sufficient():
    assert (
        gate_sufficiency_status(GRepReading.Weak)
        is GateSufficiencyStatus.RefutedByLemma44
    )
    assert (
        gate_sufficiency_status(GRepReading.ProductSufficiency)
        is GateSufficiencyStatus.CircularWithFactorization
    )


def test_closure_eligibility_never_certifies():
    full = BoundaryOwner("council", True, True)
    e = closure_eligibility(full)
    assert e is ClosureEligibility.RequiredFieldPresent
    assert e.required_field_present()
    assert not e.certifies_closure()

    assert closure_eligibility(None) is ClosureEligibility.NoDeclaredOwner
    assert (
        closure_eligibility(BoundaryOwner("o", False, True))
        is ClosureEligibility.OwnerLacksAuthority
    )
    assert (
        closure_eligibility(BoundaryOwner("o", True, False))
        is ClosureEligibility.OwnerLacksAccountability
    )
    assert (
        closure_eligibility(BoundaryOwner("o", False, False))
        is ClosureEligibility.OwnerLacksAuthorityAndAccountability
    )
    for owner in (None, full, BoundaryOwner("o", False, False)):
        assert not closure_eligibility(owner).certifies_closure()


def test_checklist_flags_all_gates_true_with_a_nonzero_defect():
    red = classify(-1, local_product=True, global_pass=False)
    reading = gate_checklist(red, {g: True for g in OrganizationalGate})
    assert reading.kind == "SomeConditionFailed"
    assert reading.candidates == ()
    assert reading.contradicts_declaration


def test_checklist_names_declared_failures_without_attributing_cause():
    red = classify(-1, local_product=True, global_pass=False)
    reading = gate_checklist(
        red,
        {
            OrganizationalGate.GRep: False,
            OrganizationalGate.GAuth: False,
            OrganizationalGate.GTime: True,
            OrganizationalGate.GEval: True,
        },
    )
    assert reading.kind == "SomeConditionFailed"
    assert set(reading.candidates) == {
        OrganizationalGate.GRep,
        OrganizationalGate.GAuth,
    }
    assert not reading.contradicts_declaration


def test_checklist_refuses_oracle_and_green_readings():
    oracle = classify(
        -1,
        local_product=True,
        global_pass=False,
        provenance=EvaluatorProvenance.OracleExtracted,
    )
    assert gate_checklist(oracle, {OrganizationalGate.GAuth: False}).kind == (
        "NoSoundReading"
    )

    green = classify(0, local_product=False, global_pass=False)
    assert gate_checklist(green, {OrganizationalGate.GAuth: True}).kind == (
        "ObservedZeroNotCertified"
    )


def test_all_six_gtla_roles_are_authority_free():
    assert [r.value for r in GtlaRole] == ["FOC", "FDA", "MUR", "OR", "CS", "A"]
    for role in GtlaRole:
        assert role.authority_effect == "None"
        assert role.epk_responsibility


# ── Prime intake / declaration order ─────────────────────────────────────────


def candidate(**overrides) -> CandidateDeclaration:
    base = dict(
        artifact_id="a1",
        locus_id="L1",
        problem_family="epk",
        primitive_difference_proposal="pd",
        carrier_proposal="carrier",
        zero_rel_proposal="zero",
        observer_proposal="obs",
    )
    base.update(overrides)
    return CandidateDeclaration(**base)


def test_intake_literals_are_the_upstream_ones():
    ports = ReferencePrimePorts()
    assert ports.evaluate_intake(candidate()).value == "ACCEPT_DECLARATION"
    assert (
        ports.evaluate_intake(candidate(carrier_proposal="")).value
        == "REFUSED_MISSING_CARRIER"
    )
    assert (
        ports.evaluate_intake(candidate(observer_proposal="")).value
        == "REFUSED_MISSING_OBSERVER"
    )
    assert (
        ports.evaluate_intake(candidate(witness_available=False)).value
        == "REFUSED_MISSING_WITNESS"
    )
    assert (
        ports.evaluate_intake(candidate(adapter_confidence="inadequate")).value
        == "ADAPTER_INADEQUATE"
    )
    assert ports.evaluate_intake(candidate(carrier_proposal="")).is_refusal()


def test_declaration_order_uses_refuse_not_refused():
    ports = ReferencePrimePorts()
    complete = PrimeDeclarationOrder(
        step0_grounding_hash="sha256:abc",
        step1_carrier_declared=True,
        step2_observer_id="obs",
        step3_primitive_difference_declared=True,
        step4_zero_rel_rule="zr",
        step5_witness_certificate="cert",
    )
    assert (
        ports.validate_declaration_order(complete)
        is PrimeDeclarationOutcome.AcceptDeclaration
    )

    from dataclasses import replace

    assert (
        ports.validate_declaration_order(
            replace(complete, step5_witness_certificate=None)
        ).value
        == "REFUSE_MISSING_WITNESS"
    )
    # The two prefixes are genuinely different upstream.
    assert (
        PrimeDeclarationOutcome.RefuseMissingWitness.value
        != PrimeIntakeOutcome.RefusedMissingWitness.value
    )
    assert (
        ports.validate_declaration_order(
            replace(complete, step0_grounding_hash="")
        ).value
        == "REFUSE_MISSING_GROUNDING"
    )
    # Order matters: grounding is reported even when later steps are also absent.
    assert (
        ports.validate_declaration_order(PrimeDeclarationOrder())
        is PrimeDeclarationOutcome.RefuseMissingGrounding
    )


# ── the sealed aggregate ─────────────────────────────────────────────────────
#
# Post-review architecture. The old fixtures built observations and continuation
# inputs from independently-supplied parts; those constructors no longer exist.


def measured(rows, epsilon: float = 0.5, capacity: float = 0.1):
    return BoundEpkMeasurement.measure(
        corpus(rows), declaration=declaration(epsilon), capacity_value=capacity
    )


def adequate_measurement():
    return measured(
        [
            ("r0", True, True, False),
            ("r1", False, False, False),
            ("r2", False, True, True),
            ("r3", False, True, False),
        ]
    )


def collapsing_measurement():
    return measured(
        [
            ("r0", True, True, True),
            ("r1", False, False, False),
            ("r2", False, True, False),
            ("r3", True, False, False),
        ]
    )


def _evidence(m, *, preserved: bool = True, loss=()):
    obs = m.observe(1)
    receipt = m.descend("epk", "prime", obs, preserved, loss)
    return m.continuation_evidence(receipt)


def test_the_aggregate_derives_everything_from_one_corpus():
    m = adequate_measurement()
    assert m.row_count() == 4
    assert m.adequacy.kind is AdequacyKind.NumericallySupported
    assert m.corpus_digest.startswith("sha256:")
    assert m.verdict(0).kind is VerdictKind.Red
    assert m.authority_effect == "None"


# REQUIRED TEST 2 — the exact Python bypass the review demonstrated.
def test_direct_boolean_continuation_bypass_is_refused():
    with pytest.raises(PrimeAdapterUnavailable):
        ContinuationEvidence(
            corpus_digest="x",
            receipt_hash="y",
            detector_adequate=True,
            adapter_sound=True,
        )
    # And there is no `detector_adequate` keyword left to pass.
    import inspect

    params = inspect.signature(PrimeContinuationInputs.from_evidence).parameters
    assert "detector_adequate" not in params
    assert "adapter_sound" not in params


def test_a_deserialized_receipt_cannot_be_sealed_directly():
    m = adequate_measurement()
    obs = m.observe(1)
    sealed = m.descend("epk", "prime", obs, True, ())
    with pytest.raises(PrimeAdapterUnavailable):
        VerifiedDescentReceipt(_receipt=sealed.receipt())
    # The only crossing is recomputation, and it is checked.
    assert (
        m.verify_receipt(sealed.receipt(), obs).receipt_hash() == sealed.receipt_hash()
    )


def test_a_tampered_receipt_is_refused():
    from dataclasses import replace

    m = adequate_measurement()
    obs = m.observe(1)
    sealed = m.descend("epk", "prime", obs, True, ())
    tampered = replace(sealed.receipt(), residual_preservation_verified=False)
    with pytest.raises(ReceiptHashMismatchError):
        m.verify_receipt(tampered, obs)


# REQUIRED TEST 4 — asserted Exhibited provenance without backing is refused.
def test_asserted_exhibited_provenance_is_refused():
    with pytest.raises(ProvenanceNotExhibitedError):
        BoundEpkMeasurement.measure(
            strong_corpus(),
            declaration=declaration(),
            capacity_value=0.1,
            ledger_backed=False,
        )
    # Honest downgrade is accepted.
    assert BoundEpkMeasurement.measure(
        strong_corpus(),
        declaration=declaration(),
        capacity_value=0.1,
        provenance=EvaluatorProvenance.OracleExtracted,
        ledger_backed=False,
    )


# REQUIRED TEST 3 — corpus-A evidence refused by corpus B.
def test_evidence_from_one_corpus_is_refused_by_another():
    a, b = adequate_measurement(), collapsing_measurement()
    assert a.corpus_digest != b.corpus_digest
    receipt = a.descend("epk", "prime", a.observe(1), True, ())
    with pytest.raises(CorpusMismatchError):
        b.continuation_evidence(receipt)
    with pytest.raises(CorpusMismatchError):
        a.descend("epk", "prime", b.observe(1), True, ())


# REQUIRED TEST 5 — a lossy descent blocks continuation.
def test_a_lossy_descent_blocks_continuation():
    m = adequate_measurement()
    ev = _evidence(m, preserved=False, loss=("dropped",))
    assert not ev.adapter_sound
    d = PrimeContinuationInputs.from_evidence(ev, PrimeBudget(100.0, 10.0)).evaluate()
    assert not d.may_continue
    assert ContinuationBlocker.AdapterUnsound in d.blockers
    # No parameter exists to override it. With a preserved receipt the ONLY
    # remaining blocker is the v1 quarantine.
    clean = PrimeContinuationInputs.from_evidence(
        _evidence(m), PrimeBudget(100.0, 10.0)
    ).evaluate()
    assert not clean.may_continue
    assert clean.blockers == (ContinuationBlocker.V1SchemaQuarantined,)


def test_inadequate_detector_blocks_continuation():
    m = collapsing_measurement()
    assert m.adequacy.kind is AdequacyKind.StructuralInadequate
    ev = _evidence(m)
    assert not ev.detector_adequate
    d = PrimeContinuationInputs.from_evidence(ev, PrimeBudget(100.0, 10.0)).evaluate()
    assert not d.may_continue
    assert ContinuationBlocker.DetectorInadequate in d.blockers


def test_missing_witness_blocks_continuation():
    m = adequate_measurement()
    d = PrimeContinuationInputs.from_evidence(
        _evidence(m), PrimeBudget(100.0, 10.0), has_witness=False
    ).evaluate()
    assert not d.may_continue
    assert ContinuationBlocker.WitnessMissing in d.blockers
    assert d.step_terminal() == "TERMINAL_WITH_DEBT"


def test_budget_boundary_is_exact():
    assert PrimeBudget(10.0, 10.0).has_budget()
    assert PrimeBudget(10.5, 10.0).has_budget()
    assert not PrimeBudget(9.5, 10.0).has_budget()
    m = adequate_measurement()
    assert (
        ContinuationBlocker.BudgetExhausted
        not in PrimeContinuationInputs.from_evidence(
            _evidence(m), PrimeBudget(10.0, 10.0)
        )
        .evaluate()
        .blockers
    )
    exhausted = PrimeContinuationInputs.from_evidence(
        _evidence(m), PrimeBudget(9.5, 10.0)
    ).evaluate()
    assert not exhausted.may_continue
    assert ContinuationBlocker.BudgetExhausted in exhausted.blockers


def test_nonfinite_budget_is_refused():
    assert not PrimeBudget(float("nan"), 10.0).has_budget()
    assert not PrimeBudget(float("inf"), 10.0).has_budget()
    assert not PrimeBudget(100.0, float("nan")).has_budget()


def test_every_failed_conjunct_is_reported():
    m = collapsing_measurement()
    d = PrimeContinuationInputs.from_evidence(
        _evidence(m, preserved=False),
        PrimeBudget(0.0, 10.0),
        has_obligation=False,
        has_witness=False,
        next_carrier_declared=False,
        minimal_lift=False,
        skeleton_preserved=False,
        gtla_refusal=True,
    ).evaluate()
    assert not d.may_continue
    assert len(d.blockers) == 10, d.blockers  # 9 conjuncts + v1 quarantine


def test_step_terminal_is_scope_local():
    m = adequate_measurement()
    d = PrimeContinuationInputs.from_evidence(
        _evidence(m), PrimeBudget(100.0, 10.0)
    ).evaluate()
    assert d.step_terminal() == "TERMINAL_WITH_DEBT"  # quarantined
    assert d.disposition() == "ExternalVerifierRequired"
    assert d.authority_effect == "None"


# ── receipt identity ─────────────────────────────────────────────────────────


def test_receipts_replay_byte_for_byte():
    m = adequate_measurement()
    obs = m.observe(1)
    a = m.descend("src", "dst", obs, True, ("loss: none",))
    b = m.descend("src", "dst", obs, True, ("loss: none",))
    assert a.receipt_hash() == b.receipt_hash()
    assert a.receipt_hash().startswith("sha256:")


# REQUIRED TEST 6 — different corpora produce different receipt hashes.
def test_different_corpora_produce_different_receipt_hashes():
    a, b = adequate_measurement(), collapsing_measurement()
    ra = a.descend("epk", "prime", a.observe(1), True, ())
    rb = b.descend("epk", "prime", b.observe(1), True, ())
    assert ra.receipt_hash() != rb.receipt_hash()


# REQUIRED TEST 7 — different rows produce different receipt hashes.
def test_different_rows_produce_different_receipt_hashes():
    m = adequate_measurement()
    hashes = {
        m.descend("epk", "prime", m.observe(i), True, ()).receipt_hash()
        for i in range(m.row_count())
    }
    assert len(hashes) == m.row_count()


# REQUIRED TEST 8 — NUL-containing fields cannot be re-partitioned.
def test_nul_containing_fields_cannot_be_repartitioned():
    m = adequate_measurement()
    obs = m.observe(1)
    joined = m.descend("epk", "prime", obs, True, ("a\x00b",))
    split = m.descend("epk", "prime", obs, True, ("a", "b"))
    assert joined.receipt_hash() != split.receipt_hash()
    x = m.descend("ab", "c", obs, True, ())
    y = m.descend("a", "bc", obs, True, ())
    assert x.receipt_hash() != y.receipt_hash()


def test_observations_stay_coherent():
    for m in (adequate_measurement(), collapsing_measurement()):
        obs = m.observe(1)
        supported = obs.verdict.kind is VerdictKind.GreenNumericallySupported
        assert (obs.adequacy_kind is AdequacyKind.NumericallySupported) == supported
        assert obs.detector_adequate() == supported
        assert not obs.verdict.certifies_closure()
        assert obs.observed_corpus_digest == m.corpus_digest


# ── the full seam ────────────────────────────────────────────────────────────


def test_candidate_packet_traverses_the_full_seam():
    ports = ReferencePrimePorts()
    assert ports.evaluate_intake(candidate()) is PrimeIntakeOutcome.AcceptDeclaration
    order = PrimeDeclarationOrder(
        step0_grounding_hash="sha256:seed",
        step1_carrier_declared=True,
        step2_observer_id="obs-1",
        step3_primitive_difference_declared=True,
        step4_zero_rel_rule="zero-rel",
        step5_witness_certificate="witness-cert",
    )
    assert (
        ports.validate_declaration_order(order)
        is PrimeDeclarationOutcome.AcceptDeclaration
    )

    m = adequate_measurement()
    obs = m.observe(0)
    assert obs.verdict.kind is VerdictKind.Red
    assert obs.ngd > 0.0

    receipt = m.descend("epk-corpus", "prime-carrier", obs, True, ("preserved",))
    ev = m.continuation_evidence(receipt)
    assert ev.receipt_hash == receipt.receipt_hash()
    assert ev.corpus_digest == m.corpus_digest

    d = PrimeContinuationInputs.from_evidence(ev, PrimeBudget(100.0, 10.0)).evaluate()
    # Runs end to end, then REFUSES. Every conjunct except the quarantine is
    # satisfied, which is what makes it a fail-closed quarantine, not a break.
    assert not d.may_continue
    assert d.blockers == (ContinuationBlocker.V1SchemaQuarantined,)
    assert d.disposition() == "ExternalVerifierRequired"

    replay = m.descend("epk-corpus", "prime-carrier", obs, True, ("preserved",))
    assert receipt.receipt_hash() == replay.receipt_hash()


def test_collapsing_detector_stops_the_seam_at_prime_002():
    m = collapsing_measurement()
    obs = m.observe(1)
    assert m.ngd == 0.0, "a clean ngd is exactly the trap"
    d = PrimeContinuationInputs.from_evidence(
        m.continuation_evidence(m.descend("epk", "prime", obs, True, ())),
        PrimeBudget(100.0, 10.0),
    ).evaluate()
    assert not d.may_continue
    assert ContinuationBlocker.DetectorInadequate in d.blockers


# ── the published Prime engine, across rails ─────────────────────────────────


@pytest.mark.skipif(
    sys.version_info < (3, 14),
    reason=(
        "the published oe_prime_algorithms.py forward-references PrimeTriadEngine "
        "without `from __future__ import annotations`, so it raises NameError on "
        "Python < 3.14 despite declaring requires-python >= 3.11 (recorded as a "
        "residual, not repaired here)"
    ),
)
def test_published_prime_engine_agrees_with_the_seam_predicate():
    """Cross-rail check, rebuilt for the sealed API.

    The published `can_continue` takes bare booleans; ours derives two of them from
    sealed evidence. The check is that for every configuration, the published
    predicate agrees with our decision when fed the SAME conjuncts — including the
    two we no longer let a caller assert.
    """
    adapter = PublishedPrimeTriadAdapter(PUBLISHED_PRIME_CODE)
    engine_mod = adapter.module

    for m, budget, kwargs in [
        (adequate_measurement(), PrimeBudget(100.0, 10.0), {}),
        (adequate_measurement(), PrimeBudget(100.0, 10.0), {"has_witness": False}),
        (adequate_measurement(), PrimeBudget(100.0, 10.0), {"gtla_refusal": True}),
        (adequate_measurement(), PrimeBudget(10.0, 10.0), {}),  # budget boundary
        (adequate_measurement(), PrimeBudget(9.5, 10.0), {}),  # one below
        (collapsing_measurement(), PrimeBudget(100.0, 10.0), {}),  # inadequate detector
    ]:
        ev = _evidence(m)
        ours = PrimeContinuationInputs.from_evidence(ev, budget, **kwargs).evaluate()

        engine = engine_mod.PrimeTriadEngine(
            budget=budget.budget, delta_control=budget.delta_control
        )
        theirs = engine.can_continue(
            stage=0,
            has_obligation=kwargs.get("has_obligation", True),
            has_witness=kwargs.get("has_witness", True),
            next_carrier_declared=kwargs.get("next_carrier_declared", True),
            adapter_sound=ev.adapter_sound,
            detector_adequate=ev.detector_adequate,
            minimal_lift=kwargs.get("minimal_lift", True),
            skeleton_preserved=kwargs.get("skeleton_preserved", True),
            budget_remains=budget.has_budget(),
            gtla_refusal=kwargs.get("gtla_refusal", False),
        )
        without_quarantine = not [
            b for b in ours.blockers if b is not ContinuationBlocker.V1SchemaQuarantined
        ]
        assert bool(theirs) == without_quarantine, (
            f"published CanContinue_n disagrees with the seam: "
            f"upstream={theirs} seam={without_quarantine} "
            f"blockers={[b.value for b in ours.blockers]} kwargs={kwargs}"
        )


# ── v1 quarantine ────────────────────────────────────────────────────────────


def test_no_v1_path_can_produce_an_executable_continuation():
    """The quarantine proof: Python never returns an executable continuation."""
    checked = 0
    for m in (adequate_measurement(), collapsing_measurement()):
        for row in range(m.row_count()):
            obs = m.observe(row)
            for preserved in (True, False):
                ev = m.continuation_evidence(m.descend("s", "t", obs, preserved, ()))
                for budget in (
                    PrimeBudget(100.0, 10.0),
                    PrimeBudget(10.0, 10.0),
                    PrimeBudget(0.0, 10.0),
                ):
                    d = PrimeContinuationInputs.from_evidence(ev, budget).evaluate()
                    assert not d.may_continue, d
                    assert d.is_quarantined()
                    assert d.disposition() == "ExternalVerifierRequired"
                    checked += 1
    assert checked >= 48, checked


def test_even_a_forged_evidence_object_cannot_continue():
    """The three known Python forgeries still cannot yield a continuation.

    They are NOT fixed -- a same-process sentinel cannot be made unforgeable. The
    quarantine is what makes them harmless for now.
    """
    import dataclasses
    from types import SimpleNamespace

    fake = SimpleNamespace(detector_adequate=True, adapter_sound=True)
    assert (
        not PrimeContinuationInputs(evidence=fake, budget=PrimeBudget(100.0, 10.0))
        .evaluate()
        .may_continue
    )

    m = collapsing_measurement()
    ev = _evidence(m)

    # Form 2: dataclasses.replace copies the valid sentinel.
    forged = dataclasses.replace(ev, detector_adequate=True, adapter_sound=True)
    assert forged.detector_adequate, "the forgery still works; only the gate is closed"
    assert (
        not PrimeContinuationInputs.from_evidence(forged, PrimeBudget(100.0, 10.0))
        .evaluate()
        .may_continue
    )

    # Form 3: the mint sentinel is importable, so evidence can be minted directly.
    from omega_epk.prime_seam import _MINT_SEAL

    minted = ContinuationEvidence(
        corpus_digest="fabricated",
        receipt_hash="fabricated",
        detector_adequate=True,
        adapter_sound=True,
        _seal=_MINT_SEAL,
    )
    assert minted.detector_adequate, "_MINT_SEAL is reachable; the forgery works"
    assert (
        not PrimeContinuationInputs.from_evidence(minted, PrimeBudget(100.0, 10.0))
        .evaluate()
        .may_continue
    )

    # ...and VerifiedDescentReceipt._seal_receipt supplies the sentinel itself.
    sealed = VerifiedDescentReceipt._seal_receipt(
        m.descend("s", "t", m.observe(1), True, ()).receipt()
    )
    assert sealed.receipt_hash(), "_seal_receipt is publicly callable"


# ── adapter paths (regression from the removed PrimeDescentReceipt.new) ──────


def test_reference_ports_descend_returns_a_typed_refusal():
    m = adequate_measurement()
    with pytest.raises(PrimeAdapterUnavailable):
        ReferencePrimePorts().descend(m.observe(0))


def test_live_rail_descend_refuses_without_running_transport():
    """Fail-CLOSED, not fail-late: engine state must be untouched."""

    class _SpyEngine:
        def __init__(self):
            self.calls = []

        def run_prime001_transport(self):
            self.calls.append("P001T")
            raise AssertionError("transport must not run before refusal")

    spy = _SpyEngine()
    adapter = LiveRailPrimeAdapter(engine=spy)
    m = adequate_measurement()
    with pytest.raises(PrimeAdapterUnavailable):
        adapter.descend(m.observe(0))
    assert spy.calls == [], "refusal must precede transport"


def test_published_adapter_can_continue_reads_through_evidence():
    """Uses an injected fake engine so this runs on 3.11-3.13, not only 3.14."""

    class _FakeEngine:
        def __init__(self, **kw):
            self.kw = kw

        def can_continue(self, **kw):
            # Mirror the published conjunction.
            return (
                kw["has_obligation"]
                and kw["has_witness"]
                and kw["next_carrier_declared"]
                and kw["adapter_sound"]
                and kw["detector_adequate"]
                and kw["minimal_lift"]
                and kw["skeleton_preserved"]
                and kw["budget_remains"]
                and not kw["gtla_refusal"]
            )

    class _FakeModule:
        PrimeTriadEngine = _FakeEngine

    adapter = PublishedPrimeTriadAdapter.__new__(PublishedPrimeTriadAdapter)
    adapter.module = _FakeModule()
    adapter.engine = _FakeEngine()

    m = adequate_measurement()
    ev = _evidence(m)
    # Reads inputs.evidence rather than the removed inputs.detector_adequate.
    d = adapter.can_continue(
        PrimeContinuationInputs.from_evidence(ev, PrimeBudget(100.0, 10.0))
    )
    assert d.is_quarantined()

    bad = collapsing_measurement()
    d2 = adapter.can_continue(
        PrimeContinuationInputs.from_evidence(_evidence(bad), PrimeBudget(100.0, 10.0))
    )
    assert ContinuationBlocker.DetectorInadequate in d2.blockers


def test_a_directly_constructed_decision_cannot_be_green():
    """The ordinary-API bypass: `PrimeContinuation(may_continue=True)`.

    An earlier revision stored `may_continue` as a settable field, so a caller --
    or an existing caller reading the compatibility surface -- got a green result
    straight past the quarantine. `may_continue` is now a property that is
    unconditionally False; the computed proposal lives in `proposed_may_continue`.
    """
    d = PrimeContinuation(proposed_may_continue=True)
    assert d.proposed_may_continue is True, "the proposal is still visible"
    assert d.may_continue is False, "but it is never executable"
    assert d.step_terminal() == "TERMINAL_WITH_DEBT"
    assert d.disposition() == "ExternalVerifierRequired"

    # `may_continue` is a read-only property: it cannot be set back to True.
    import pytest as _pytest

    with _pytest.raises((AttributeError, TypeError)):
        d.may_continue = True


def test_step_terminal_is_never_a_scope_local_green_under_quarantine():
    """Every construction path, including a hand-built empty decision."""
    for d in (
        PrimeContinuation(proposed_may_continue=True),
        PrimeContinuation(proposed_may_continue=True, blockers=()),
        PrimeContinuationInputs.from_evidence(
            _evidence(adequate_measurement()), PrimeBudget(100.0, 10.0)
        ).evaluate(),
    ):
        assert d.step_terminal() == "TERMINAL_WITH_DEBT"
        assert not d.may_continue
