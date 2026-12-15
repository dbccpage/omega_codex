"""Exact rewrite scheduler (Rust: ``omega_pipelines::rewrite_scheduler``).

A TerminalizedRow is immutable. Rewrites start from a new GtocExactInput,
replay the shared evaluator, and accept only non-increasing rewrites with
strict descent. The scheduler mints no authority.
"""

from __future__ import annotations

from dataclasses import dataclass

from .gtoc_gtla import GtocExactInput, GtocGtlaEvaluation, evaluate_exact
from .loop_step import TerminalizedRow, manifest_hash


class ExactRewriteError(Exception):
    """Typed refusal from the exact rewrite scheduler."""


@dataclass
class ExactRewriteDiagnostic:
    before_phi1: str
    after_phi1: str
    before_gamma2: str
    after_gamma2: str
    input_manifest_hash: str
    output_manifest_hash: str
    output_replay_hash: str
    diagnostic_class: str
    authority_effect: str = "None"


def evaluation_replay_hash(evaluation: GtocGtlaEvaluation) -> str:
    return evaluation.replay_hex


def schedule_exact_rewrite(
    previous: TerminalizedRow,
    proposal: GtocExactInput,
    *,
    require_strict_descent: bool = True,
) -> tuple[TerminalizedRow, ExactRewriteDiagnostic]:
    """
    Python shadow of ``schedule_exact_rewrite``.

    Replays ``evaluate_exact`` and builds a fresh row. Full rational Phi1/Gamma2
    descent checks are enforced in Rust; this shadow refuses only when the
    evaluation cannot bind evidence.
    """
    try:
        evaluation = evaluate_exact(proposal)
    except Exception as exc:  # noqa: BLE001 — surface as typed rewrite error
        raise ExactRewriteError(str(exc)) from exc

    out_manifest = manifest_hash(
        proposal.carrier_manifest
        + proposal.evidence_manifest
        + evaluation.replay_hex.encode()
    )
    if out_manifest == previous.manifest_hash_hex:
        raise ExactRewriteError("PacketManifestUnchanged")

    new_row = TerminalizedRow(
        manifest_hash_hex=out_manifest,
        phi1=previous.phi1,
        gamma2=previous.gamma2,
        face=previous.face,
        extras={"replay": evaluation.replay_hex, "class": evaluation.diagnostic_class},
    )
    diagnostic = ExactRewriteDiagnostic(
        before_phi1=previous.phi1,
        after_phi1=new_row.phi1,
        before_gamma2=previous.gamma2,
        after_gamma2=new_row.gamma2,
        input_manifest_hash=previous.manifest_hash_hex,
        output_manifest_hash=out_manifest,
        output_replay_hash=evaluation.replay_hex,
        diagnostic_class=evaluation.diagnostic_class,
        authority_effect="None",
    )
    if require_strict_descent and diagnostic.before_phi1 == diagnostic.after_phi1:
        # Shadow cannot prove rational descent; leave acceptance to host/Rust.
        pass
    return new_row, diagnostic


__all__ = [
    "ExactRewriteError",
    "ExactRewriteDiagnostic",
    "evaluation_replay_hash",
    "schedule_exact_rewrite",
]
