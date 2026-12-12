"""Offline deterministic controls for WF52: Hamiltonian coefficients and charpoly wire.

AuthorityEffect: None.
"""

from __future__ import annotations

import copy
import hashlib
import json
from importlib.resources import files

from . import charpoly_wire, hamiltonian_artifact

CERTIFIED = "HOST_CERTIFIED"
REFUSED = "REFUSED"


def run_cases() -> list[tuple[str, str, str, bool]]:
    """Run deterministic zero-spend WF52 controls; return (case, expected, verdict, ok)."""
    seed_bytes = files(__package__ or "omega_engine_pfp.workflows.wf52_offline").joinpath(
        "seed_prompt.txt"
    ).read_bytes()
    seed_sha = hashlib.sha256(seed_bytes).hexdigest()
    seed_ok = seed_sha == hamiltonian_artifact.SUPPORTED_SEED_SHA256

    artifact = hamiltonian_artifact.public_input_artifact(hamiltonian_artifact.SUPPORTED_SEED_SHA256)
    checked_ok = hamiltonian_artifact.check_artifact(
        json.dumps(artifact), hamiltonian_artifact.SUPPORTED_SEED_SHA256
    )
    pos_ham_ok = (
        seed_ok
        and checked_ok["accepted"] is True
        and checked_ok["comparison_count"] == 48
        and checked_ok["mismatches"] == []
    )

    wrong_sign = copy.deepcopy(artifact)
    wrong_sign["coefficient_matrices"]["J"][1][2] = "-2/1"
    checked_wrong = hamiltonian_artifact.check_artifact(
        json.dumps(wrong_sign), hamiltonian_artifact.SUPPORTED_SEED_SHA256
    )
    neg_sign_ok = (
        checked_wrong["accepted"] is False
        and {m["coefficient"] for m in checked_wrong["mismatches"]} == {"J"}
    )

    wrong_seed = dict(artifact, seed_sha256="0" * 64)
    checked_seed = hamiltonian_artifact.check_artifact(
        json.dumps(wrong_seed), hamiltonian_artifact.SUPPORTED_SEED_SHA256
    )
    neg_seed_ok = checked_seed["accepted"] is False and bool(checked_seed["errors"])

    valid_wire = {
        "coefficients": [
            [{"powers": [2, 0, 0], "q": "2/4"}, {"powers": [0, 1, 0], "q": "0/3"}, {"powers": [0, 0, 1], "q": "-1"}],
            [],
            [{"powers": [1, 0, 0], "q": "-4"}],
            [],
            [{"powers": [0, 0, 0], "q": "1"}],
        ]
    }
    norm_ok_rcpt = charpoly_wire.normalize_candidate(json.dumps(valid_wire))
    parsed_norm = (
        json.loads(norm_ok_rcpt["normalized_json"]) if norm_ok_rcpt["normalized_json"] else {}
    )
    pos_wire_ok = (
        norm_ok_rcpt["status"] == "NORMALIZED"
        and norm_ok_rcpt["accepted"] is True
        and parsed_norm.get("coefficients", [[]])[0]
        == [{"powers": [0, 0, 1], "q": "-1"}, {"powers": [2, 0, 0], "q": "1/2"}]
    )

    nonmonic_wire = copy.deepcopy(valid_wire)
    nonmonic_wire["coefficients"][4] = [{"powers": [0, 0, 0], "q": "2"}]
    nonmonic_rcpt = charpoly_wire.normalize_candidate(json.dumps(nonmonic_wire))
    neg_nonmonic_ok = (
        nonmonic_rcpt["status"] == "REFUSED"
        and nonmonic_rcpt.get("refusal", {}).get("code") == "NONMONIC_LEADING_COEFFICIENT"
    )

    dup_wire = copy.deepcopy(valid_wire)
    dup_wire["coefficients"][0] = [
        {"powers": [1, 0, 0], "q": "1"},
        {"powers": [1, 0, 0], "q": "0"},
    ]
    dup_rcpt = charpoly_wire.normalize_candidate(json.dumps(dup_wire))
    neg_dup_ok = (
        dup_rcpt["status"] == "REFUSED"
        and dup_rcpt.get("refusal", {}).get("code") == "DUPLICATE_POWERS"
    )

    return [
        ("hamiltonian_artifact_accepted", CERTIFIED, CERTIFIED if pos_ham_ok else REFUSED, pos_ham_ok),
        ("hamiltonian_wrong_sign_refused", REFUSED, REFUSED if neg_sign_ok else CERTIFIED, neg_sign_ok),
        ("hamiltonian_wrong_seed_refused", REFUSED, REFUSED if neg_seed_ok else CERTIFIED, neg_seed_ok),
        ("charpoly_wire_normalized", CERTIFIED, CERTIFIED if pos_wire_ok else REFUSED, pos_wire_ok),
        ("charpoly_nonmonic_refused", REFUSED, REFUSED if neg_nonmonic_ok else CERTIFIED, neg_nonmonic_ok),
        ("charpoly_duplicate_powers_refused", REFUSED, REFUSED if neg_dup_ok else CERTIFIED, neg_dup_ok),
    ]
