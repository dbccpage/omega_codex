"""W-027 Kleene check and W-028 lift/descent. AuthorityEffect: None.

W-028 calls parse_packet, u_0, and d_1. The level-0 packet descends to
itself. A packet that is not level-0-active returns NonDescentReceipt.
route() is not called: it needs a RegimeK.

W-027 does not invent check(q, x). decide_k is the closest function, and
importing it pulls omega_engine_pfp. Timeout is not an exhaustion status
in that file.
"""

from __future__ import annotations

import sys
import types
from pathlib import Path

import pytest

MOSCOW = Path(__file__).resolve().parents[1]
TOWER = MOSCOW / "symbol_game" / "pfp" / "domain" / "tower"
SEARCH_PY = (
    MOSCOW
    / "pfp"
    / "anomalon_main"
    / "domain"
    / "bounded_contexts"
    / "mathematics"
    / "solvers"
    / "search.py"
)
CHECK_RECORD_PY = (
    MOSCOW / "pfp" / "anomalon_main" / "infrastructure" / "reach" / "receipt.py"
)


def _package(name: str, directory: Path) -> types.ModuleType:
    module = types.ModuleType(name)
    module.__path__ = [str(directory)]
    module.__package__ = name
    module.__file__ = str(directory / "__init__.py")
    sys.modules[name] = module
    return module


def _mount_tower() -> None:
    """Load the symbol_game tower without running a relocated package initializer."""
    root = MOSCOW / "symbol_game" / "pfp"
    _package("sgpfp", root)
    _package("sgpfp.domain", root / "domain")
    _package("sgpfp.domain.tower", TOWER)


def test_t_w027_001_no_pass_fail_unknown_checker() -> None:
    """check(q, x) is absent. decide_k records budget_unknown before enumeration."""
    text = SEARCH_PY.read_text(encoding="utf-8")
    assert "def decide_k(" in text
    assert "def check(" not in text
    assert "BUDGET_UNKNOWN" in text
    assert "Timeout" not in text
    assert '"TIMEOUT"' not in text
    assert text.index("if declared > EVAL_BUDGET:") < text.index("for delta in iter_class")
    assert CHECK_RECORD_PY.is_file()
    assert "def check_record(" in CHECK_RECORD_PY.read_text(encoding="utf-8")
    pytest.fail(
        "no check(q, x) returns Pass, Fail(w), or Unknown(r). "
        f"Closest is {SEARCH_PY}::decide_k, which returns grade budget_unknown "
        "and Exhaustion status BUDGET_UNKNOWN before iter_class, and "
        f"{CHECK_RECORD_PY}::check_record, which refuses RR-EXHAUSTION. "
        "Timeout is not an exhaustion status. Unknown treated as Pass is not "
        "implemented because that checker is absent."
    )


def test_t_w028_001_descent_of_the_level0_lift() -> None:
    """d_1(u_0(x)) == x for the genesis packet. A non-level-0 packet does not descend."""
    _mount_tower()
    from sgpfp.domain.tower.parser import parse_packet  # noqa: E402
    from sgpfp.domain.tower.updown_maps import NonDescentReceipt, d_1, u_0  # noqa: E402

    genesis = parse_packet("<>")
    lifted = u_0(genesis)
    retracted = d_1(lifted)
    assert retracted == genesis
    assert retracted is genesis

    atom = parse_packet("<0>")
    receipt = d_1(atom)
    assert type(receipt) is NonDescentReceipt
    assert receipt.original == atom
    assert receipt != genesis
    with pytest.raises(ValueError, match="level-0-active"):
        u_0(atom)
