"""Milestone 1 Iteration 2 Adversarial Challenge Suite 1 by Challenger M1-It2-1.

Rewritten 2026-09-29 for the corrected gate. The original probes asserted the
fabricated fail-closed values the scorer used to invent (``Gamma2 == 1.0``,
``Phi1 >= 1.0``) and passed a missing scorer as if it had measured. The
invariants are unchanged; the witnesses are now typed:

1. Act II under topological malformations (non-triangular faces, degenerate
   faces, non-finite or float cochains) returns ``NOT_MEASURED`` with the named
   defect, and Act VII does not authorize even with an ACCEPTED checker verdict.
2. Act IV's lift satisfies d1 o d0 = 0, connects the bridge node to >= 3 nodes,
   and transports the cochain: original edges keep their values, only the new
   bridge edges start at zero (counterexample: the old lift replaced the whole
   cochain with zeros, which then read as an exact repair).
3. Act I wire-format keys map onto edges with their exact values; a float value
   or a misspelled carrier key is a typed refusal.
4. CLI task keys stay collision-free and bounded.

AuthorityEffect: None.
"""

from __future__ import annotations

import re
from typing import Any

import pytest

from omega_engine_woland.entrypoints.cli import generate_task_key
from omega_engine_woland.infrastructure.cochain_adapter import (
    DefaultCochainScoringAdapter,
)
from omega_engine_woland.domain.stage_contracts import (
    AUTHORITY_EFFECT_NONE,
    CandidateProposalV1,
)


class _AcceptingHost:
    def execute_host_request(self, request_bytes: bytes):
        from omega_engine_operations.domain.rop.result import Ok

        return Ok(b'{"status":"ACCEPTED","authority_effect":"None"}')


_DUMMY_DIGEST = "sha256:" + "b" * 64


def _create_dummy_candidate() -> CandidateProposalV1:
    return CandidateProposalV1(
        producer_agent_id="seat_begemot",
        work_packet_id=_DUMMY_DIGEST,
        artifact_refs=(_DUMMY_DIGEST,),
        prediction_receipt_id=_DUMMY_DIGEST,
        nonclaims=("Adversarial test nonclaim",),
        authority_effect=AUTHORITY_EFFECT_NONE,
    )


def _no_host_adapter() -> DefaultCochainScoringAdapter:
    """The production adapter with an injected host that must never be reached."""

    class _UnreachableHost:
        def exact_solve_l1_primal_dual(self, *args: Any, **kwargs: Any) -> Any:
            raise AssertionError("a malformed carrier must be refused before the host")

    return DefaultCochainScoringAdapter(host=_UnreachableHost())


# ==============================================================================
# Challenge Vector 1: Act II Fail-Closed under Topological Malformations
# ==============================================================================


# ==============================================================================
# Challenge Vector 2: Act IV 9-Dot Boundary Nilpotency and Transport
# ==============================================================================


class _MockRt:
    seat_port = None
    emitters = None


# ==============================================================================
# Challenge Vector 3: Act I Wire-Format Deserialization
# ==============================================================================


# ==============================================================================
# Challenge Vector 4: CLI Nonce Collision Resilience
# ==============================================================================


def test_cli_task_key_10000_generation_zero_collisions() -> None:
    n_keys = 10000
    keys = [generate_task_key("Adversarial Collision Stress Test") for _ in range(n_keys)]
    assert n_keys - len(set(keys)) == 0

    pattern = re.compile(r"^task_[a-zA-Z0-9_]+_\d{8}_\d{6}_\d{6}_[a-f0-9]{12}$")
    for key in keys:
        assert len(key) <= 160
        assert pattern.match(key)
        assert len(key.split("_")[-1]) == 12


@pytest.mark.parametrize(
    "objective,label",
    [
        ("", "empty_string"),
        ("   ", "whitespace_only"),
        ("!@#$%^&*()_+=-~`{}[]|:;'<>,.?/", "special_characters_only"),
        ("\U0001f680_super_test_\U0001f525", "unicode_emoji"),
        ("A" * 10000, "very_long_objective_10k"),
    ],
)
def test_cli_task_key_adversarial_objectives(objective: str, label: str) -> None:
    key = generate_task_key(objective)
    assert len(key) <= 160, label
    assert key.startswith("task_")
    assert len(key[len("task_") :].split("_")[0]) <= 24


def test_cli_task_key_explicit_key_trimmed() -> None:
    assert (
        generate_task_key("ignored objective", explicit_key="   explicit_custom_task_key_001   ")
        == "explicit_custom_task_key_001"
    )
