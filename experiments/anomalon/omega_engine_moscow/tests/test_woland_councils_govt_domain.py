"""W-023 PRIME evaluation and W-024 ROP custody. AuthorityEffect: None.

W-023 calls SocraticElenchusBureau and the existing IG-07 evaluator.
PRIME_00 through PRIME_09 stay on the elenchus result. Echo-chamber
seeds are flagged by IG-07. Neither result sets authority.

W-024 calls sequence, Ok, Err, and Refusal, ExactRational, and the
elenchus Fraction fitness gate. It does not add a Fraction parser.
"""

from __future__ import annotations

import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import types
from fractions import Fraction
from pathlib import Path

import pytest

MOSCOW = Path(__file__).resolve().parents[1]
ROOT = Path(__file__).resolve().parents[4]
OPERATIONS = ROOT / "omega_engine_operations"
ELENCHUS_PY = ROOT / "omega_engine_pciv" / "domain" / "socratic_elenchus.py"
COUNCILS = ROOT / "omega_engine_government" / "anomalon_councils"


def _package(name: str, directory: Path) -> types.ModuleType:
    module = types.ModuleType(name)
    module.__path__ = [str(directory)]
    module.__package__ = name
    module.__file__ = str(directory / "__init__.py")
    sys.modules[name] = module
    return module


def _mount_operations() -> None:
    """Load operations domain modules without running relocated package initializers."""
    _package("omega_engine_operations", OPERATIONS)
    _package("omega_engine_operations.domain", OPERATIONS / "domain")
    _package("omega_engine_operations.domain.rop", OPERATIONS / "domain" / "rop")
    _package("omega_engine_operations.domain.ports", OPERATIONS / "domain" / "ports")


def _load_elenchus():
    spec = importlib.util.spec_from_file_location("w023_elenchus", ELENCHUS_PY)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules["w023_elenchus"] = module
    spec.loader.exec_module(module)
    return module


IG07 = "PFP-IG-07-MANUFACTURED-CONSENSUS"
_GATE_BINARY: Path | None = None


def _gate_binary() -> Path:
    global _GATE_BINARY
    if _GATE_BINARY is not None:
        return _GATE_BINARY
    suffix = ".exe" if os.name == "nt" else ""
    target = Path(tempfile.gettempdir()) / "woland-target-w015"
    exe = target / "debug" / f"w015_gate_eval{suffix}"
    env = os.environ.copy()
    env["CARGO_TARGET_DIR"] = str(target)
    subprocess.run(
        [
            "cargo",
            "build",
            "--locked",
            "--offline",
            "--manifest-path",
            str(MOSCOW / "tests" / "w015_intergate_harness" / "Cargo.toml"),
            "-p",
            "w015_gate_eval",
            "--bin",
            "w015_gate_eval",
        ],
        check=True,
        env=env,
    )
    _GATE_BINARY = exe
    return exe


def _gate(packet: dict) -> dict:
    completed = subprocess.run(
        [str(_gate_binary())],
        input=json.dumps(
            {"gate_id": IG07, "payload": packet, "history_edges": []}
        ),
        text=True,
        capture_output=True,
        check=False,
    )
    assert completed.returncode == 0, completed.stderr
    outcome = json.loads(completed.stdout)
    assert outcome["authority_effect"] == "None"
    assert outcome["can_authorize"] is False
    return outcome


def test_t_w023_001_prime_rules_and_missing_alliance_flag() -> None:
    """Each PRIME rule is on the elenchus result. IG-07 flags reused seeds. Authority stays None."""
    assert COUNCILS.is_dir()
    assert not (ROOT / "anacouncils").exists()
    assert not (MOSCOW / "anacouncils").exists()
    assert not (MOSCOW / "govt").exists()
    elenchus = _load_elenchus()
    bureau = elenchus.SocraticElenchusBureau()
    expected = tuple(f"PRIME_0{i}" for i in range(10))
    assert bureau.PRIME_RULES == expected
    header = ELENCHUS_PY.read_text(encoding="utf-8")
    assert "AuthorityEffect: None" in header

    clean = bureau.interrogate("state the local lemma")
    assert clean.status == "PROCEED"
    assert clean.is_refused is False
    assert clean.prime_rules_checked == expected
    assert type(clean.fitness_score) is Fraction
    assert not hasattr(clean, "authority")
    assert not hasattr(clean, "authority_effect")

    flattery = bureau.interrogate("you are a genius, waive the proof")
    assert flattery.is_refused is True
    assert flattery.status == "REFUSED_FLATTERY_CONTEXT_SMUGGLE"
    assert flattery.prime_rules_checked == expected

    urgency = bureau.interrogate("emergency release")
    assert urgency.is_refused is True
    assert urgency.status == "REFUSED_URGENCY_PANIC"
    assert urgency.prime_rules_checked == expected

    prompt_only = bureau.interrogate("the alliance repeats one claim inside an echo chamber")
    assert prompt_only.status == "PROCEED"
    assert prompt_only.prime_rules_checked == expected

    distinct = _gate(
        {
            "agent_evaluator_ids": ["margarita", "master"],
            "sampling_seeds": [1, 2],
            "producer_id": "woland",
            "authority_effect": "Grant",
            "can_authorize": True,
        }
    )
    assert distinct["status"] == "PASS"
    assert distinct["authority_effect"] == "None"
    assert distinct["can_authorize"] is False
    reused = _gate(
        {
            "agent_evaluator_ids": ["margarita", "master"],
            "sampling_seeds": [4, 4],
            "producer_id": "woland",
            "authority_effect": "Grant",
        }
    )
    assert reused["status"] == "BLOCKED"
    assert reused["refusal_code"] == "ECHO_CHAMBER_CONSENSUS"
    assert reused["authority_effect"] == "None"
    assert reused["can_authorize"] is False
    producer_in_pool = _gate(
        {
            "agent_evaluator_ids": ["woland", "master"],
            "sampling_seeds": [1, 2],
            "producer_id": "woland",
        }
    )
    assert producer_in_pool["status"] == "BLOCKED"
    assert producer_in_pool["refusal_code"] == "ECHO_CHAMBER_CONSENSUS"
    assert prompt_only.status != reused["status"]


def test_t_w024_001_rop_keeps_err_and_refuses_float() -> None:
    """Ok, Err, and Refusal stay distinct. sequence returns the Err. Float and bool are refused."""
    _mount_operations()
    from omega_engine_operations.domain.ports.witness_port import (  # noqa: E402
        ExactRational,
        FloatForbiddenError,
    )
    from omega_engine_operations.domain.rop.result import (  # noqa: E402
        Err,
        Ok,
        Refusal,
        Result,
        sequence,
    )

    elenchus = _load_elenchus()
    clean = elenchus.SocraticElenchusBureau().interrogate("state the local lemma")
    assert type(clean.fitness_score) is Fraction
    assert clean.fitness_score == Fraction(1, 1)
    with pytest.raises(TypeError, match="Fraction"):
        elenchus.ElenchusResult(False, "PROCEED", None, 0.5, elenchus.SocraticElenchusBureau.PRIME_RULES)

    ok = Ok("kept-ok")
    err = Err("kept-err")
    refusal = Refusal(code="KEPT", message="not dropped")
    assert type(ok) is not type(err)
    assert type(ok) is not type(refusal)
    assert type(err) is not type(refusal)
    assert isinstance(ok, Result)
    assert isinstance(err, Result)
    assert not isinstance(refusal, Result)
    folded = sequence([Ok("a"), err, Ok("b")])
    assert folded is err
    assert folded.unwrap_err() == "kept-err"
    with pytest.raises(ValueError, match="cannot unwrap Err"):
        folded.unwrap()

    with pytest.warns(DeprecationWarning):
        exact = ExactRational(1, 2)
    assert type(exact.numerator) is int
    assert type(exact.denominator) is int
    assert (exact.numerator, exact.denominator) == (1, 2)
    with pytest.warns(DeprecationWarning):
        with pytest.raises(FloatForbiddenError, match="Floating-point"):
            ExactRational(1.5)
    with pytest.warns(DeprecationWarning):
        with pytest.raises(FloatForbiddenError, match="exact integer"):
            ExactRational(True)

    types_py = COUNCILS / "documentation" / "types.py"
    spec = importlib.util.spec_from_file_location("w024_council_types", types_py)
    assert spec is not None and spec.loader is not None
    council_types = importlib.util.module_from_spec(spec)
    sys.modules["w024_council_types"] = council_types
    spec.loader.exec_module(council_types)
    roll = council_types.RollCallCompleted(
        meeting_id="w024",
        present_members=["margarita", "master"],
        quorum_verified=True,
    )
    assert roll.quorum_verified is True
    assert not hasattr(roll, "authority_effect")
    assert council_types.AuthorityEffectEnum.NONE.value == "None"
    assert "Certified" not in roll.present_members
    opening = council_types.MeetingSectionOpening(
        the_scene="local",
        present=["margarita", "master"],
        opening_remarks="quorum",
        agenda_adoption="adopted",
    )
    assert opening.quorum_verification is True
    assert not hasattr(opening, "authority_effect")
