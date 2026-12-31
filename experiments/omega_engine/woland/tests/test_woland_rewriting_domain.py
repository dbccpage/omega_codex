"""W-027 Kleene check and W-028 lift/descent. AuthorityEffect: None.

W-028 calls parse_packet, u_0, and d_1. The level-0 packet descends to
itself. A packet that is not level-0-active returns NonDescentReceipt.

W-027 calls Kleene3Logic and the domain decide_k. There is no check(q, x).
Unknown stays Unknown. A closed exhaustion is the only extension status.
Timeout is not an exhaustion status. The research-engine route needs the
19L57G1 vendor, which this checkout does not have.
"""

from __future__ import annotations

import importlib.util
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


def _mount_solvers() -> None:
    """Load domain decide_k. domain/exact is absent; solvers already use mathematics/exact."""
    root = MOSCOW / "pfp" / "anomalon_main"
    math = root / "domain" / "bounded_contexts" / "mathematics"
    _package("omega_engine_pfp", root)
    _package("omega_engine_pfp.domain", root / "domain")
    _package("omega_engine_pfp.domain.ports", root / "domain" / "ports")
    _package("omega_engine_pfp.domain.value_objects", root / "domain" / "value_objects")
    _package("omega_engine_pfp.domain.errors", root / "domain" / "errors")
    _package("omega_engine_pfp.domain.bounded_contexts", root / "domain" / "bounded_contexts")
    _package("omega_engine_pfp.domain.bounded_contexts.mathematics", math)
    _package("omega_engine_pfp.domain.bounded_contexts.mathematics.exact", math / "exact")
    _package("omega_engine_pfp.domain.exact", math / "exact")
    _package("omega_engine_pfp.domain.bounded_contexts.mathematics.solvers", math / "solvers")


def test_t_w027_001_no_pass_fail_unknown_checker(monkeypatch: pytest.MonkeyPatch) -> None:
    """Pass, Fail, and Unknown stay distinct. Unknown does not extend or pass."""
    text = SEARCH_PY.read_text(encoding="utf-8")
    assert "def decide_k(" in text
    assert "def check(" not in text
    assert text.index("if declared > EVAL_BUDGET:") < text.index("for delta in iter_class")
    receipt = CHECK_RECORD_PY.read_text(encoding="utf-8")
    assert "def check_record(" in receipt
    assert "RR-EXHAUSTION" in receipt

    kleene = _load_kleene()
    logic = kleene.Kleene3Logic
    assert logic.kleene_and(logic.K_TRUE, logic.K_TRUE) == logic.K_TRUE
    assert logic.kleene_and(logic.K_TRUE, logic.K_FALSE) == logic.K_FALSE
    unknown_join = logic.kleene_and(logic.K_TRUE, logic.K_UNKNOWN)
    assert unknown_join == logic.K_UNKNOWN
    assert unknown_join != logic.K_TRUE
    checks = (logic.K_TRUE, logic.K_UNKNOWN)
    assert logic.K_FALSE not in checks
    folded = logic.K_TRUE
    for value in checks:
        folded = logic.kleene_and(folded, value)
    assert folded == logic.K_UNKNOWN
    conserved = kleene.DDAEventRecord(2, 0, 0, "step", 1, 1, 0, 0, 0, 0, 0, 1)
    exhausted = kleene.DDAEventRecord(0, 0, 0, "step", 1, 0, 0, 0, 0, 0, 0, 0)
    assert logic.evaluate_fuel_status(conserved) == logic.K_TRUE
    assert logic.evaluate_fuel_status(exhausted) == logic.K_UNKNOWN
    assert logic.evaluate_fuel_status(exhausted) != logic.K_TRUE

    _mount_solvers()
    from omega_engine_pfp.domain.bounded_contexts.mathematics.solvers.encoding import (  # noqa: E402
        encode,
    )
    from omega_engine_pfp.domain.bounded_contexts.mathematics.solvers.guards import (  # noqa: E402
        ResourceBound,
    )
    from omega_engine_pfp.domain.bounded_contexts.mathematics.solvers.kinds import (  # noqa: E402
        Total,
    )
    from omega_engine_pfp.domain.bounded_contexts.mathematics.solvers.regimek import (  # noqa: E402
        BASE,
        host,
    )
    from omega_engine_pfp.domain.bounded_contexts.mathematics.solvers import (  # noqa: E402
        search as solver_search,
    )
    from omega_engine_pfp.domain.bounded_contexts.mathematics.solvers.structure import (  # noqa: E402
        FiniteStructure,
    )

    encoded = encode(FiniteStructure((("elem", 1),), (), ()))
    element = encoded.form("elem")
    claim_forms = frozenset(range(encoded.n_claim_forms()))
    found = solver_search.decide_k(host(encoded.history, claim_forms, ()), BASE, ResourceBound(1))
    assert found.grade == "unique_delta"
    assert found.exhaustion.status == "FOUND"
    link = encoded.n_claim_forms()
    requirement = Total(
        "reach",
        ((element, ("x",)),),
        ((link, ("x", "y", "x")), (element, ("y",))),
    )
    regime = host(encoded.history, claim_forms, (requirement,), ((3, (element, element, element)),))
    closed = solver_search.decide_k(regime, BASE, ResourceBound(2))
    assert closed.grade == "none"
    assert closed.exhaustion.status == "CLOSED"
    extension_statuses = ("CLOSED", "CLOSED_BY_THEOREM")
    assert closed.exhaustion.status in extension_statuses
    assert found.exhaustion.status not in extension_statuses
    count = solver_search.class_size_formula(regime, BASE, ResourceBound(2), True)
    assert count > 0
    monkeypatch.setattr(solver_search, "EVAL_BUDGET", count - 1)
    enumerated: list[object] = []
    real_iter = solver_search.iter_class

    def _counting(*args: object) -> object:
        enumerated.append(args)
        return real_iter(*args)  # type: ignore[arg-type]

    monkeypatch.setattr(solver_search, "iter_class", _counting)
    unknown = solver_search.decide_k(regime, BASE, ResourceBound(2))
    assert unknown.grade == "budget_unknown"
    assert unknown.grade != found.grade
    assert unknown.exhaustion.status == "BUDGET_UNKNOWN"
    assert unknown.exhaustion.status not in extension_statuses
    assert unknown.exhaustion.theorem == "class_over_budget"
    assert enumerated == []
    status_note = solver_search.Exhaustion.__annotations__["status"]
    assert "Timeout" not in status_note
    assert "BUDGET_UNKNOWN" in status_note


def _load_kleene():
    path = MOSCOW / "symbol_game" / "pfp" / "domain" / "sn_tower" / "sn_verification.py"
    spec = importlib.util.spec_from_file_location("w027_kleene", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules["w027_kleene"] = module
    spec.loader.exec_module(module)
    return module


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
