"""M15 — Rabbit determinism as a test: two full runs, byte-identical outputs.

THEORETICAL MINIMUM
  INVARIANT  The whole Rabbit walk (bundle -> licensed DDA trace -> owner
             emission) is deterministic: no timestamps, no randomness. Two
             independent runs produce identical fingerprints, tape, and
             receipt bytes/hash.
  BREAK      A timestamp, dict-order dependence, or randomness leaks into
             any fingerprinted surface.
  WITNESS    Equality of fingerprint tuples, tape strings, canonical bytes,
             and replay hashes across two fresh pipeline constructions.
  MUTATION   Add a run counter (or any varying field) to the receipt's
             canonical payload -> red.

AuthorityEffect: None throughout.
"""

from __future__ import annotations

import hashlib

from omega_discrete_deformation_algebra.rabbit_intake import (
    Prime001TransportReceipt,
    RABBIT_PROMPT,
    RabbitIntakePipeline,
    build_rabbit_loss_ledger,
)
from omega_discrete_deformation_algebra.receipt_emission import emit_gtla_receipt


def _one_full_run():
    pipeline = RabbitIntakePipeline(RABBIT_PROMPT)
    packets = pipeline.build_diagnostic_packet_bundle()
    loss_ledger = build_rabbit_loss_ledger()
    prime001 = Prime001TransportReceipt(
        receipt_id="prime001_rabbit_v1",
        source_carrier="RabbitPrompt",
        target_carrier="SymbolicOdeCarrier",
        residual_preservation_verified=True,
    )
    engine, tape = pipeline.execute_admitted_dda_trace(
        include_symbolic_carrier=True,
        loss_ledger=loss_ledger,
        lce_licensed=True,
        prime001_receipt=prime001,
    )
    emission = emit_gtla_receipt(
        claim_id="RABBIT_PROMPT_V1",
        claim_sha256=hashlib.sha256(RABBIT_PROMPT.encode("utf-8")).hexdigest(),
        scope="rabbit-intake-finite-example",
        engine=engine,
        diagnostic_bundle=packets,
        loss_ledger=loss_ledger,
    )
    return {
        "fingerprints": tuple(pkt.residual_fingerprint for pkt in packets),
        "step_witness_hashes": tuple(r.witness_hash for r in engine.receipts),
        "tape": tape,
        "receipt_bytes": emission.receipt.canonical_bytes(),
        "replay_hash": emission.receipt.replay_hash,
        "witness_hash": emission.witness.replay_hash,
    }


class TestTwoRunDeterminism:
    def test_two_independent_runs_are_byte_identical(self) -> None:
        first = _one_full_run()
        second = _one_full_run()
        assert first["fingerprints"] == second["fingerprints"]
        assert first["step_witness_hashes"] == second["step_witness_hashes"]
        assert first["tape"] == second["tape"]
        assert first["receipt_bytes"] == second["receipt_bytes"]
        assert first["replay_hash"] == second["replay_hash"]
        assert first["witness_hash"] == second["witness_hash"]
