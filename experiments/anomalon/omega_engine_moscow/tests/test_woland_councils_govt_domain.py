"""W-023 PRIME evaluation and W-024 ROP custody. AuthorityEffect: None.

W-023 calls SocraticElenchusBureau.interrogate. The bureau checks
PRIME_00 through PRIME_09 and refuses flattery and urgency. It has no
alliance or echo-chamber pattern and the result has no authority field.

W-024 calls sequence, Ok, Err, and Refusal, ExactRational, and the
elenchus Fraction fitness gate. It does not add a Fraction parser.
"""

from __future__ import annotations

import importlib.util
import sys
import types
from fractions import Fraction
from pathlib import Path

import pytest

MOSCOW = Path(__file__).resolve().parents[1]
OPERATIONS = MOSCOW / "operations"
ELENCHUS_PY = MOSCOW / "pciv" / "moscow" / "pciv" / "domain" / "elenchus.py"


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


def test_t_w023_001_prime_rules_and_missing_alliance_flag() -> None:
    """Each PRIME rule is on the result. An echo-chamber fixture is not flagged."""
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

    echo = bureau.interrogate("the alliance repeats one claim inside an echo chamber")
    assert echo.status == "PROCEED"
    assert echo.is_refused is False
    assert echo.contradiction is None
    pytest.fail(
        "SocraticElenchusBureau evaluates PRIME_00 through PRIME_09 and refuses "
        "flattery and urgency at AuthorityEffect None. The result has no authority "
        "field. It does not flag an alliance or echo-chamber fixture."
    )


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
