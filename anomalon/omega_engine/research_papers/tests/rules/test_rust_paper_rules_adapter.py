"""The native paper-rules adapter refuses instead of deciding in Python.

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from anomalon.omega_engine.operations.domain.rop.result import Err, Ok, Refusal
from anomalon.omega_engine.research_papers.domain.rules import ports
from anomalon.omega_engine.research_papers.domain.rules.base_rule import PaperContext
from anomalon.omega_engine.research_papers.domain.rules.packaging_rules import ManifestBijectionRule
from anomalon.omega_engine.research_papers.infrastructure.rules.rust_paper_rules import (
    RustPaperRules,
    package_wire,
    python_syntax_facts,
)


class _Host:
    def __init__(self, answer: object) -> None:
        self.answer = answer

    def invoke_runtime_with_file(self, action: str, payload: object, *, file_action: str) -> object:
        del action, payload, file_action
        return self.answer

    def invoke_runtime(self, action: str, payload: object) -> object:
        del action, payload
        return self.answer


CTX = PaperContext.from_dict({"README.md": "x", "blob.bin": b"\xff\x00"})


def test_missing_host_is_a_typed_refusal() -> None:
    refusal = Refusal(code="HOST_BINARY_MISSING", message="no host", locus="test", details=())
    with pytest.raises(ports.PaperRulesUnavailableError) as raised:
        RustPaperRules(_Host(Err(refusal))).evaluate(CTX, ["R_MANIFEST_BIJECTION"])
    assert raised.value.code == "HOST_BINARY_MISSING"


def test_native_refusal_keeps_its_code() -> None:
    answer = Ok({"success": False, "error": "PAPER_RULE_UNKNOWN: R_NOPE"})
    with pytest.raises(ports.PaperRulesUnavailableError) as raised:
        RustPaperRules(_Host(answer)).evaluate(CTX, ["R_NOPE"])
    assert raised.value.code == "PAPER_RULE_UNKNOWN"


def test_unbound_port_refuses(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(ports, "_PORT", None)
    with pytest.raises(ports.PaperRulesUnavailableError) as raised:
        ManifestBijectionRule().evaluate(CTX)
    assert raised.value.code == "PAPER_RULES_ADAPTER_UNBOUND"


def test_package_wire_carries_text_and_bytes() -> None:
    assert package_wire(CTX) == {
        "files": [{"path": "README.md", "text": "x"}, {"path": "blob.bin", "hex": "ff00"}]
    }


def test_syntax_facts_follow_ast() -> None:
    facts = python_syntax_facts("try:\n    import x\nexcept (ImportError, os.error):\n    pass\nassert len(a) >= 12\n")
    assert facts["handlers"] == [{"line": 3, "types": ["ImportError", "error"], "body": ["Pass"]}]
    assert facts["asserts"][0]["ops"] == ["GtE"]
    assert facts["asserts"][0]["right"]["int"] == "12"
    assert facts["asserts"][0]["left"]["calls"] == ["len"]
    assert python_syntax_facts("def (:\n") == {"syntax_error": True}


def test_large_package_travels_through_the_bound_file() -> None:
    big = PaperContext.from_dict({"README.md": "word " * 40_000})
    result = ManifestBijectionRule().evaluate(big)
    assert not result.passed
