"""Pinned checker execution keeps I/O and nested execution out of the builtin map."""

from omega_engine_pfp.infrastructure.reach.targets import CheckerLoadError, load_checker

_BENIGN = b"""
STAGE = 1
ROW_SHA256 = "row"
CODES = ("R_EMPTY_INPUT", "R_VERDICT_FIELD")
OWN_NEGATIVE = None
OWN_NEGATIVE_CODE = "R_EMPTY_INPUT"
STRUCTURE_MAPS = ()

def check(payload):
    if not isinstance(payload, dict):
        return ("REFUSED", "R_EMPTY_INPUT")
    return ("PASS", None)
"""


def test_benign_pinned_checker_loads() -> None:
    module = load_checker(_BENIGN, "benign")
    assert module.check({}) == ("PASS", None)
    builtins_map = module.__dict__["__builtins__"]
    assert "open" not in builtins_map
    assert "exec" not in builtins_map
    assert "eval" not in builtins_map


def test_pinned_checker_open_is_refused() -> None:
    source = _BENIGN.replace(
        b'    return ("PASS", None)\n',
        b'    open("secret.txt")\n    return ("PASS", None)\n',
    )
    module = load_checker(source, "opens")
    try:
        module.check({})
    except NameError as exc:
        assert "open" in str(exc)
    else:
        raise AssertionError("open remained available")


def test_pinned_checker_import_os_is_refused() -> None:
    try:
        load_checker(b"import os\n" + _BENIGN, "os_import")
    except CheckerLoadError as exc:
        assert "os" in str(exc)
    else:
        raise AssertionError("os import loaded")
