"""Universal evidence-only obstruction pass for paper proposals.

The solver consumes a Symbol Game seed packet and a typed model proposal,
routes the declared finite carrier through exact cochain, integer parity, and
finite spectral checks, then returns a replay-verifiable receipt payload.

Pipeline-generated modules contain data and a call back into this solver;
they never contain model-authored executable code and never edit a paper.
Human acceptance remains external.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Mapping

from omega_contract_core.kinds import AuthorityEffect
from omega_discrete_deformation_algebra import FiniteCochainComplex
from omega_solvers.finite_cochain_obstruction_solver import analyze_finite_cochain
from omega_replay import DescentWitness, ReplayTracePacket
from omega_solvers.finite_cochain_law_solver import solve_finite_boolean_cochain_laws
from omega_solvers.q_obstruction_solver import (
    Q_AUTHORITY_EFFECT,
    QObstructionInput,
    QObstructionInputDegree1,
    QObstructionSolver,
    parity_shadow_check,
    solve_degree1,
)
from omega_symbol_game.research_packets import (
    ClaimKind,
    ResearchClaim,
    ResearchProposal,
    ResearchSeedPacket,
    ResearchStepPacket,
    StepRealization,
    canonical_bytes,
    digest_payload,
)


UNIVERSAL_RECEIPT_SCHEMA = "omega.universal_obstruction_receipt.v1"
UNIVERSAL_VERIFIER_ID = "omega-python:universal-obstruction-solver.v1"


def unsupported_obligation_reason(obligation: str) -> str:
    """Generic, obligation-agnostic reason a single finite witness is insufficient.

    One finite carrier and one declared 1-cochain decide a single classification;
    they never establish the universal/quantified statement named by an
    obligation. This text is deliberately generic: the previous wording hard-coded
    a PL-GTOC-11-specific claim about "group-closure or coboundary-homomorphism
    laws" and would have mislabelled unrelated obligations (e.g. the PL-GTOC-15
    duration exactness/residual obligation, which is about exactness of a duration
    cochain, not group laws).
    """

    return (
        "one finite carrier and one declared 1-cochain witness a single "
        f"classification; they do not establish the universal statement of {obligation}"
    )


class UniversalSolverRefusal(ValueError):
    """Typed fail-closed refusal for malformed or overclaimed inputs."""


def parse_research_proposal(
    packet: ResearchSeedPacket,
    payload: Mapping[str, Any],
) -> ResearchProposal:
    """Strictly parse one provider payload into a packet-bound proposal."""

    required = {
        "authority_effect",
        "claims",
        "cochain_problem",
        "declared_cochain_verdict",
        "model_id",
        "proof_obligations",
        "proposal_id",
        "proposed_change",
        "requested_terminal",
        "schema_version",
        "seed_sha256",
        "summary",
        "target_path",
    }
    if set(payload) != required:
        missing = sorted(required - set(payload))
        extra = sorted(set(payload) - required)
        raise UniversalSolverRefusal(
            f"proposal field mismatch; missing={missing}; extra={extra}"
        )
    if payload["schema_version"] != "omega.research_proposal.v1":
        raise UniversalSolverRefusal("unsupported research proposal schema")
    if payload["authority_effect"] != "none":
        raise UniversalSolverRefusal("proposal attempted a non-none authority effect")
    if payload["seed_sha256"] != packet.packet_sha256:
        raise UniversalSolverRefusal(
            "proposal seed hash does not match the request packet"
        )
    if payload["model_id"] != packet.proposer_id:
        raise UniversalSolverRefusal(
            "provider/model identity does not match the proposer packet"
        )

    try:
        claims = tuple(
            ResearchClaim(
                claim_id=claim["claim_id"],
                text=claim["text"],
                kind=ClaimKind(claim["kind"]),
                hypotheses=tuple(claim.get("hypotheses", ())),
                evidence_refs=tuple(claim.get("evidence_refs", ())),
                falsifier=claim.get("falsifier", ""),
            )
            for claim in payload["claims"]
        )
        return ResearchProposal(
            proposal_id=payload["proposal_id"],
            seed_sha256=payload["seed_sha256"],
            model_id=payload["model_id"],
            target_path=payload["target_path"],
            summary=payload["summary"],
            proposed_change=payload["proposed_change"],
            claims=claims,
            proof_obligations=tuple(payload["proof_obligations"]),
            cochain_problem=payload["cochain_problem"],
            declared_cochain_verdict=payload["declared_cochain_verdict"],
            requested_terminal=payload["requested_terminal"],
            authority_effect=AuthorityEffect.None_,
        )
    except (KeyError, TypeError, ValueError) as error:
        raise UniversalSolverRefusal(f"invalid research proposal: {error}") from error


def _fraction_text(value: Any) -> str:
    return f"{value.numerator}/{value.denominator}"


def _exact_payload(problem: Mapping[str, Any]) -> dict[str, Any]:
    try:
        dimensions = tuple(problem["dimensions"])
        complex_ = FiniteCochainComplex.from_rows(
            dimensions=dimensions,
            d0=problem["d0"],
            d1=problem["d1"],
        )
        analysis = analyze_finite_cochain(complex_, problem["beta"])
    except (KeyError, TypeError, ValueError) as error:
        raise UniversalSolverRefusal(
            f"invalid finite cochain problem: {error}"
        ) from error
    return {
        "authority_effect": analysis.authority_effect,
        "beta": [_fraction_text(value) for value in analysis.beta],
        "coefficient_domain": analysis.coefficient_domain,
        "closure_defect": [_fraction_text(value) for value in analysis.closure_defect],
        "complex_defect": [
            [_fraction_text(value) for value in row] for row in analysis.complex_defect
        ],
        "evidence_sha256": analysis.evidence_sha256,
        "primitive_witness": None
        if analysis.primitive_witness is None
        else [_fraction_text(value) for value in analysis.primitive_witness],
        "residual_representative": None
        if analysis.residual_representative is None
        else [_fraction_text(value) for value in analysis.residual_representative],
        "period_witness": None
        if analysis.period_witness is None
        else [_fraction_text(value) for value in analysis.period_witness],
        "period_boundary_defect": None
        if analysis.period_boundary_defect is None
        else [_fraction_text(value) for value in analysis.period_boundary_defect],
        "period_pairing": None
        if analysis.period_pairing is None
        else _fraction_text(analysis.period_pairing),
        "period_is_boundary": analysis.period_is_boundary,
        "verdict": analysis.verdict.value,
    }


def _all_integers(problem: Mapping[str, Any]) -> bool:
    return all(
        not isinstance(value, bool) and isinstance(value, int)
        for key in ("d0", "d1")
        for row in problem[key]
        for value in row
    )


def _mechanical_payload(problem: Mapping[str, Any]) -> dict[str, Any]:
    exact = _exact_payload(problem)
    dimensions = tuple(problem["dimensions"])
    c0_dimension, c1_dimension, _ = dimensions
    if c0_dimension < 1 or c1_dimension < 1:
        raise UniversalSolverRefusal(
            "spectral parity requires positive C0 and C1 dimensions"
        )
    d0 = problem["d0"]
    d1 = problem["d1"]
    solver = QObstructionSolver()
    q0 = solver.solve(
        QObstructionInput.from_rows(
            d0,
            [[0.0 for _ in range(c0_dimension)] for _ in range(c0_dimension)],
        )
    )
    q1 = solve_degree1(
        solver,
        QObstructionInputDegree1.from_rows(
            d0=d0,
            d1=d1,
            defect_potential=[
                [0.0 for _ in range(c1_dimension)] for _ in range(c1_dimension)
            ],
        ),
    )
    parity = None
    boolean_laws = None
    if _all_integers(problem):
        reoriented = [[-value for value in row] for row in d0]
        parity = parity_shadow_check(d0, d1, reoriented).canonical_payload()
        law_receipt = solve_finite_boolean_cochain_laws(dimensions, d0, d1)
        boolean_laws = {
            **law_receipt.canonical_payload(),
            "evidence_sha256": law_receipt.evidence_sha256,
        }
    return {
        "authority_effect": "none",
        "exact_cochain": exact,
        "boolean_cochain_laws": boolean_laws,
        "parity_shadow": parity,
        "q_degree0": {
            "authority_effect": Q_AUTHORITY_EFFECT.lower(),
            "converged": q0.diagnostics.converged,
            "evidence_sha256": q0.value.evidence_sha256,
            "receipt": q0.value.canonical_payload(),
        },
        "q_degree1": {
            "authority_effect": Q_AUTHORITY_EFFECT.lower(),
            "converged": q1.diagnostics.converged,
            "evidence_sha256": q1.value.evidence_sha256,
            "receipt": q1.value.canonical_payload(),
        },
    }


def _target_sha256(packet: ResearchSeedPacket, target_path: str) -> str:
    for item in packet.corpus.files:
        if item.path == target_path:
            return item.sha256
    raise UniversalSolverRefusal("proposal target is not present in the frozen corpus")


@dataclass(frozen=True)
class UniversalObstructionReceipt:
    """Hash-bound result of one universal finite obstruction pass."""

    payload: Mapping[str, Any]
    receipt_sha256: str

    @classmethod
    def from_payload(cls, payload: Mapping[str, Any]) -> "UniversalObstructionReceipt":
        return cls(payload=dict(payload), receipt_sha256=digest_payload(payload))

    def canonical_payload(self) -> dict[str, Any]:
        return {**dict(self.payload), "receipt_sha256": self.receipt_sha256}


def build_universal_obstruction_receipt(
    packet: ResearchSeedPacket,
    proposal: ResearchProposal,
) -> UniversalObstructionReceipt:
    """Evaluate the proposal's declared finite carrier without promoting it."""

    if proposal.seed_sha256 != packet.packet_sha256:
        raise UniversalSolverRefusal("proposal is not bound to the seed packet")
    if proposal.model_id != packet.proposer_id:
        raise UniversalSolverRefusal("proposal/model identity mismatch")
    if proposal.cochain_problem is None:
        raise UniversalSolverRefusal(
            "universal solver requires a declared cochain problem"
        )
    carrier_sha256 = _target_sha256(packet, proposal.target_path)
    problem = dict(proposal.cochain_problem)
    mechanical = _mechanical_payload(problem)
    mechanical_sha256 = digest_payload(mechanical)
    local_verdict_matches = (
        proposal.declared_cochain_verdict == mechanical["exact_cochain"]["verdict"]
    )
    step_packet = ResearchStepPacket(
        carrier_sha256=carrier_sha256,
        proposal_sha256=proposal.proposal_sha256,
        round_index=packet.round_index,
        step_index=1,
        realization=StepRealization.MECHANICAL,
        verifier_id=UNIVERSAL_VERIFIER_ID,
        mechanical_evidence_sha256=mechanical_sha256,
    )
    trace = step_packet.to_replay_trace(
        gate_receipt_sha256=mechanical_sha256,
        status="evidence_only_human_review_required",
    )
    DescentWitness.from_verified_replay(trace, trace.replay_hash)
    unsupported = [
        {
            "proof_obligation": obligation,
            "reason": unsupported_obligation_reason(obligation),
        }
        for obligation in proposal.proof_obligations
    ]
    body = {
        "schema_version": UNIVERSAL_RECEIPT_SCHEMA,
        "authority_effect": "none",
        "seed_packet_sha256": packet.packet_sha256,
        "proposal_sha256": proposal.proposal_sha256,
        "target_path": proposal.target_path,
        "target_carrier_sha256": carrier_sha256,
        "cochain_problem": problem,
        "mechanical_evidence": mechanical,
        "mechanical_evidence_sha256": mechanical_sha256,
        "local_declared_verdict_matches": local_verdict_matches,
        "supported_local_claims": [claim.claim_id for claim in proposal.claims]
        if local_verdict_matches
        else [],
        "unsupported_paper_obligations": unsupported,
        "loss_ledger": [
            {
                "bridge": "exact rational cochain -> finite real spectral carrier",
                "loss": "exact arithmetic becomes floating diagnostic evidence",
            },
            {
                "bridge": "oriented integer cochain -> mod-2 parity shadow",
                "loss": "sign and orientation information is intentionally forgotten",
            },
            {
                "bridge": "one supplied beta -> universal algebra laws",
                "loss": "no exhaustive closure or homomorphism quantification is supplied",
            },
        ],
        "paper_update_disposition": "REFUSE_PROMOTION",
        "next_actions": [
            "enumerate the finite coefficient carrier and check closure, identity, inverse, and associativity",
            "check delta0 and delta1 homomorphism laws pointwise on the full declared finite domains",
            "obtain an independent adversarial receipt",
            "submit any paper diff to Jeremy for explicit acceptance",
        ],
        "replay_trace": trace.canonical_payload(),
        "replay_hash": trace.replay_hash,
    }
    return UniversalObstructionReceipt.from_payload(body)


def replay_dda_payload(payload: Mapping[str, Any]) -> str:
    """Recompute a generated DDA module and return its verified receipt hash."""

    checked = dict(payload)
    stated_hash = checked.pop("receipt_sha256", None)
    if checked.get("schema_version") != UNIVERSAL_RECEIPT_SCHEMA:
        raise UniversalSolverRefusal("DDA receipt schema mismatch")
    if checked.get("authority_effect") != "none":
        raise UniversalSolverRefusal("DDA payload attempted authority")
    recomputed_mechanical = _mechanical_payload(checked["cochain_problem"])
    if canonical_bytes(recomputed_mechanical) != canonical_bytes(
        checked["mechanical_evidence"]
    ):
        raise UniversalSolverRefusal("DDA mechanical replay mismatch")
    if digest_payload(recomputed_mechanical) != checked["mechanical_evidence_sha256"]:
        raise UniversalSolverRefusal("DDA mechanical evidence hash mismatch")
    trace = ReplayTracePacket(**checked["replay_trace"])
    DescentWitness.from_verified_replay(trace, checked["replay_hash"])
    computed_hash = digest_payload(checked)
    if stated_hash != computed_hash:
        raise UniversalSolverRefusal("DDA receipt hash mismatch")
    return computed_hash


__all__ = [
    "UNIVERSAL_RECEIPT_SCHEMA",
    "UNIVERSAL_VERIFIER_ID",
    "UniversalObstructionReceipt",
    "UniversalSolverRefusal",
    "build_universal_obstruction_receipt",
    "parse_research_proposal",
    "replay_dda_payload",
    "unsupported_obligation_reason",
]
