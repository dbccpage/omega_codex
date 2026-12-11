"""Projection loss custody, strict input contracts and native finite measurements."""

from __future__ import annotations

import json
from dataclasses import replace
from fractions import Fraction as Q

import pytest

from omega_engine_operating_system.adapters.rust_host.ffi import (
    locate_host_binary,
    projection_input_digest,
)
from omega_engine_operations.domain.rop.result import Err, Ok, Refusal
from omega_engine_woland.domain.evidence import MeasurementStatus, ObstructionMeasurementV1
from omega_engine_woland.domain.network import Network
from omega_engine_woland.domain.projection import (
    AdapterLossLedger,
    HumanProblemCarrier,
    NativeProjectionEvidenceV1,
    NormalResidual,
    ProjectionRetraction,
    ProjectionStatus,
    SourceSpan,
    projection_request_digest,
)
from omega_engine_woland.infrastructure.projection_adapter import (
    NativeProjectionAdapter,
    ProjectionCochainScoringAdapter,
)
from omega_engine_woland.use_cases.project_human_problem import ProjectHumanProblem


def fixture(
    prompt: str = "ab bc ac; preserve this context",
) -> tuple[HumanProblemCarrier, ProjectionRetraction]:
    carrier = HumanProblemCarrier(
        prompt,
        Network(("a", "b", "c"), (("a", "b"), ("a", "c"), ("b", "c")), (("a", "b", "c"),)),
        (
            SourceSpan(0, 0, 2, "edge a-b rate"),
            SourceSpan(2, 3, 5, "edge b-c rate"),
            SourceSpan(1, 6, 8, "edge a-c rate"),
        ),
    )
    p = ((Q(1), Q(0)), (Q(0), Q(0)))
    r = ProjectionRetraction(
        "authored-rate-space-v1",
        (p, p, p),
        ((Q(1), Q(1, 2)), (Q(0), Q(1, 2)), (Q(1), Q(1, 2))),
        ((Q(1), Q(0)),) * 3,
        Q(1, 2),
        ("Coordinates supplied exactly; no decimal inference.",),
        ("Finite carrier excludes continuum refinement.",),
    )
    return carrier, r


class EvidencePort:
    """Scripted measurement for testing loss handling, not mathematical parity."""

    def measure(self, carrier, retraction):
        measured = ObstructionMeasurementV1(
            MeasurementStatus.MEASURED, "scripted-test-port", Q(2), Q(2), 1, ("a->b",), True
        )
        return Ok(
            NativeProjectionEvidenceV1(
                measured,
                tuple(NormalResidual(i, (Q(0), Q(1, 2)), Q(1, 2)) for i in range(3)),
                (Q(1), Q(0), Q(1)),
                projection_request_digest(carrier, retraction),
                (),
            )
        )


def test_logs_every_uncovered_byte_and_all_declared_approximations():
    carrier, retraction = fixture()
    receipt = ProjectHumanProblem(EvidencePort()).execute(carrier, retraction).unwrap()
    assert receipt.status is ProjectionStatus.MEASURED
    dropped = [e for e in receipt.loss_ledger.entries if e.kind == "DROPPED_CONTEXT"]
    assert [(e.source_start, e.source_end, e.detail) for e in dropped] == [
        (2, 3, " "),
        (5, 6, " "),
        (8, len(carrier.prompt.encode("utf-8")), "; preserve this context"),
    ]
    assert any(e.detail == retraction.precision_boundaries[0] for e in receipt.loss_ledger.entries)
    assert any(
        e.detail == retraction.continuum_approximations[0] for e in receipt.loss_ledger.entries
    )
    assert len([e for e in receipt.loss_ledger.entries if e.kind == "NORMAL_RESIDUAL"]) == 3
    assert receipt.loss_ledger.prompt_digest == carrier.prompt_digest
    assert receipt.loss_ledger.projection_digest == retraction.projection_digest


def test_tolerance_exceedance_refuses_without_discarding_evidence():
    carrier, retraction = fixture()
    receipt = (
        ProjectHumanProblem(EvidencePort())
        .execute(carrier, replace(retraction, epsilon_proj=Q(1, 3)))
        .unwrap()
    )
    assert receipt.status is ProjectionStatus.REFUSED and not receipt.is_admissible
    assert receipt.refusal_code == "PROJECTION_TOLERANCE_EXCEEDED"
    assert receipt.measurement.phi1 == Q(2)
    assert len(receipt.normal_residuals) == 3
    assert len([e for e in receipt.loss_ledger.entries if e.kind == "PROJECTION_OBSTRUCTION"]) == 3


def test_native_unavailability_keeps_loss_ledger_and_never_mints_zero():
    class Absent:
        def measure(self, carrier, retraction):
            return Err(Refusal("HOST_BINARY_NOT_FOUND", "native host missing", "test"))

    carrier, retraction = fixture()
    receipt = ProjectHumanProblem(Absent()).execute(carrier, retraction).unwrap()
    assert receipt.status is ProjectionStatus.NOT_MEASURED
    assert receipt.measurement.phi1 is None and receipt.measurement.gamma2 is None
    assert any(e.kind == "DROPPED_CONTEXT" for e in receipt.loss_ledger.entries)
    assert any(e.kind == "MEASUREMENT_UNAVAILABLE" for e in receipt.loss_ledger.entries)


def test_ledger_replay_rejects_truncation_and_mutation():
    carrier, retraction = fixture()
    ledger = ProjectHumanProblem(EvidencePort()).execute(carrier, retraction).unwrap().loss_ledger
    assert AdapterLossLedger.from_dict(ledger.to_dict()) == ledger
    truncated = ledger.to_dict()
    truncated["entries"].pop()
    with pytest.raises(ValueError, match="LossLedgerTampered"):
        AdapterLossLedger.from_dict(truncated)
    mutated = ledger.to_dict()
    mutated["entries"][0]["detail"] = "pretend no semantic context was lost"
    with pytest.raises(ValueError, match="LossLedgerTampered"):
        AdapterLossLedger.from_dict(mutated)


@pytest.mark.parametrize("value", [True, 1.0, "1", 1])
def test_retraction_refuses_inexact_rate_types(value):
    _, retraction = fixture()
    with pytest.raises(TypeError):
        replace(retraction, rates=((Q(1), value),) * 3)


def test_source_and_carrier_declarations_fail_closed():
    carrier, retraction = fixture()
    with pytest.raises(ValueError, match="PROMPT_BOUND_EXCEEDED"):
        replace(carrier, max_prompt_bytes=2)
    with pytest.raises(ValueError, match="overlap"):
        replace(
            carrier,
            source_spans=(
                SourceSpan(0, 0, 4, "first"),
                SourceSpan(1, 2, 6, "second"),
                SourceSpan(2, 6, 8, "third"),
            ),
        )
    with pytest.raises(ValueError, match="canonical basis"):
        replace(carrier, network=Network(("a", "b", "c"), (("b", "a"), ("a", "c"), ("b", "c"))))
    with pytest.raises(ValueError, match="MISSING_FACE_BOUNDARY"):
        replace(
            carrier, network=Network(("a", "b", "c"), (("a", "b"), ("a", "c")), (("a", "b", "c"),))
        )
    with pytest.raises(ValueError, match="CARRIER_DEGREE_UNLICENSED"):
        replace(carrier, network=replace(carrier.network, tetrahedra=(("a", "b", "c", "d"),)))
    with pytest.raises(ValueError, match="same nonempty edge"):
        replace(retraction, rates=retraction.rates[:-1])


def test_utf8_spans_and_exact_type_equality():
    carrier, _ = fixture()
    with pytest.raises(ValueError, match="UTF-8"):
        replace(
            carrier,
            prompt="ébcdeabc",
            source_spans=(
                SourceSpan(0, 0, 1, "split"),
                SourceSpan(1, 2, 4, "second"),
                SourceSpan(2, 4, 6, "third"),
            ),
        )

    class OtherCarrier(HumanProblemCarrier):
        pass

    subclass = OtherCarrier(
        carrier.prompt, carrier.network, carrier.source_spans, carrier.max_prompt_bytes
    )
    assert carrier != subclass


def test_adapter_rejects_answer_for_a_different_input_before_replay():
    class Misbound:
        def __init__(self):
            self.calls = []

        def invoke_runtime(self, action, payload):
            self.calls.append(action)
            return Ok(
                {
                    "success": True,
                    "result": {
                        "schema_version": "omega.symbol-game.projection-receipt.v1",
                        "input_digest": "f" * 64,
                        "authority_effect": "None",
                    },
                }
            )

    carrier, retraction = fixture()
    host = Misbound()
    result = NativeProjectionAdapter(host).measure(carrier, retraction)
    assert result.is_err and result.unwrap_err().code == "PROJECTION_INPUT_BINDING_MISMATCH"
    assert host.calls == ["projection_evaluate"]


def _native():
    located = locate_host_binary()
    if located.is_err:
        pytest.skip("native Symbol Game host is not built")
    return NativeProjectionAdapter()


def test_native_projection_measures_retained_cochain_and_normal_rate():
    carrier, retraction = fixture()
    receipt = ProjectHumanProblem(_native()).execute(carrier, retraction).unwrap()
    assert receipt.status is ProjectionStatus.MEASURED, receipt.to_dict()
    assert receipt.projected_cochain == (Q(1), Q(0), Q(1))
    assert receipt.measurement.phi1 == Q(2) and receipt.measurement.gamma2 == Q(2)
    assert tuple(r.vector for r in receipt.normal_residuals) == ((Q(0), Q(1, 2)),) * 3
    assert tuple(r.l1_norm for r in receipt.normal_residuals) == (Q(1, 2),) * 3
    assert len(receipt.native_outcomes_json) == 2


def test_native_nonidempotent_projector_refuses_and_preserves_ledger():
    carrier, retraction = fixture()
    p = ((Q(2), Q(0)), (Q(0), Q(0)))
    receipt = (
        ProjectHumanProblem(_native())
        .execute(carrier, replace(retraction, projectors=(p,) * 3))
        .unwrap()
    )
    assert receipt.status is ProjectionStatus.NOT_MEASURED
    assert receipt.refusal_code == "PROJECTOR_NOT_IDEMPOTENT"
    assert any(e.kind == "MEASUREMENT_UNAVAILABLE" for e in receipt.loss_ledger.entries)


def test_scoring_cannot_reuse_measurement_for_changed_cochain_or_lifted_carrier():
    carrier, retraction = fixture()
    receipt = ProjectHumanProblem(EvidencePort()).execute(carrier, retraction).unwrap()
    receipt = replace(
        receipt,
        input_digest="sha256:"
        + projection_input_digest(NativeProjectionAdapter.payload(carrier, retraction)),
    )
    scorer = ProjectionCochainScoringAdapter(carrier, retraction, receipt)
    cochain = dict(zip(carrier.network.edges, receipt.projected_cochain, strict=True))
    assert not scorer.identify_obstructions(carrier.network, cochain).unwrap().is_measured
    changed = dict(cochain)
    changed[("a", "b")] = Q(0)
    assert not scorer.identify_obstructions(carrier.network, changed).unwrap().is_measured
    changed[("a", "b")] = 1.0
    assert not scorer.identify_obstructions(carrier.network, changed).unwrap().is_measured
    lifted = replace(carrier.network, tetrahedra=(("a", "b", "c", "d"),))
    assert not scorer.identify_obstructions(lifted, cochain).unwrap().is_measured
    assert (
        not scorer.identify_obstructions(
            carrier.network, {(u, v): Q(0) for u, v in carrier.network.edges}
        )
        .unwrap()
        .is_measured
    )
    with pytest.raises(ValueError, match="SOURCE_BINDING"):
        ProjectionCochainScoringAdapter(
            replace(carrier, prompt=carrier.prompt + " changed"), retraction, receipt
        )


def test_refused_projection_can_never_supply_zero_repair_to_existing_bout():
    carrier, retraction = fixture()
    retraction = replace(retraction, epsilon_proj=Q(0))
    receipt = ProjectHumanProblem(EvidencePort()).execute(carrier, retraction).unwrap()
    receipt = replace(
        receipt,
        input_digest="sha256:"
        + projection_input_digest(NativeProjectionAdapter.payload(carrier, retraction)),
    )
    scorer = ProjectionCochainScoringAdapter(carrier, retraction, receipt)
    measured = scorer.identify_obstructions(
        carrier.network, dict(zip(carrier.network.edges, receipt.projected_cochain, strict=True))
    ).unwrap()
    assert not measured.is_measured and measured.phi1 is None and measured.gamma2 is None


def test_usecase_rejects_unbound_evidence_preserving_loss_ledger():
    class Unbound(EvidencePort):
        def measure(self, carrier, retraction):
            return Ok(
                replace(
                    super().measure(carrier, retraction).unwrap(), input_digest="sha256:" + "a" * 64
                )
            )

    carrier, retraction = fixture()
    receipt = ProjectHumanProblem(Unbound()).execute(carrier, retraction).unwrap()
    assert receipt.status is ProjectionStatus.NOT_MEASURED
    assert receipt.refusal_code == "PROJECTION_INPUT_BINDING_MISMATCH"
    assert receipt.measurement.phi1 is None
    assert any(entry.kind == "DROPPED_CONTEXT" for entry in receipt.loss_ledger.entries)


def test_forged_zero_with_correct_input_hash_and_no_native_receipt_cannot_score():
    carrier = HumanProblemCarrier(
        "ab", Network(("a", "b"), (("a", "b"),)), (SourceSpan(0, 0, 2, "declared rate one"),)
    )
    retraction = ProjectionRetraction("identity", (((Q(1),),),), ((Q(1),),), ((Q(1),),), Q(0))

    class Forged:
        def measure(self, carrier, retraction):
            return Ok(
                NativeProjectionEvidenceV1(
                    ObstructionMeasurementV1(
                        MeasurementStatus.MEASURED,
                        "self-authored",
                        Q(0),
                        Q(0),
                        certificate_verified=True,
                    ),
                    (NormalResidual(0, (Q(0),), Q(0)),),
                    (Q(0),),
                    projection_request_digest(carrier, retraction),
                    (),
                )
            )

    receipt = ProjectHumanProblem(Forged()).execute(carrier, retraction).unwrap()
    measured = (
        ProjectionCochainScoringAdapter(carrier, retraction, receipt)
        .identify_obstructions(carrier.network, {("a", "b"): Q(0)})
        .unwrap()
    )
    assert not measured.is_measured and not measured.is_exact_joint_zero()
    assert measured.reason == "PROJECTION_NATIVE_RECEIPT_MISSING"


def test_native_scorer_rejects_mutated_measured_and_normal_fields():
    carrier, retraction = fixture()
    receipt = ProjectHumanProblem(_native()).execute(carrier, retraction).unwrap()
    assert receipt.is_admissible, receipt.to_dict()
    forged = replace(receipt, measurement=replace(receipt.measurement, phi1=Q(0), gamma2=Q(0)))
    scorer = ProjectionCochainScoringAdapter(carrier, retraction, forged)
    cochain = dict(zip(carrier.network.edges, receipt.projected_cochain, strict=True))
    assert (
        scorer.identify_obstructions(carrier.network, cochain).unwrap().reason
        == "PROJECTION_RECEIPT_FIELDS_MISMATCH"
    )
    forged = replace(
        receipt,
        normal_residuals=(replace(receipt.normal_residuals[0], l1_norm=Q(0)),)
        + receipt.normal_residuals[1:],
    )
    assert (
        not ProjectionCochainScoringAdapter(carrier, retraction, forged)
        .identify_obstructions(carrier.network, cochain)
        .unwrap()
        .is_measured
    )

    for field in ("phi1", "normal_l1"):
        original = json.loads(receipt.native_outcomes_json[0])
        if field == "phi1":
            original["result"]["functional_receipt"]["phi1"] = "0"
        else:
            original["result"]["normal_residuals"][0]["l1_norm"] = "0"
        forged = replace(
            receipt, native_outcomes_json=(json.dumps(original), receipt.native_outcomes_json[1])
        )
        scored = (
            ProjectionCochainScoringAdapter(carrier, retraction, forged)
            .identify_obstructions(carrier.network, cochain)
            .unwrap()
        )
        assert not scored.is_measured and scored.reason == "PROJECTION_REPLAY_REJECTED"


def test_native_tolerance_refusal_cannot_be_relabeled_measured():
    carrier, retraction = fixture()
    retraction = replace(retraction, epsilon_proj=Q(0))
    receipt = ProjectHumanProblem(_native()).execute(carrier, retraction).unwrap()
    assert receipt.status is ProjectionStatus.REFUSED, receipt.to_dict()
    forged = replace(receipt, status=ProjectionStatus.MEASURED, refusal_code=None)
    scored = (
        ProjectionCochainScoringAdapter(carrier, retraction, forged)
        .identify_obstructions(
            carrier.network, dict(zip(carrier.network.edges, forged.projected_cochain, strict=True))
        )
        .unwrap()
    )
    assert not scored.is_measured and scored.reason == "PROJECTION_TOLERANCE_EXCEEDED"
