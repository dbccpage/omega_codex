"""The native paper-rules adapter refuses instead of deciding in Python.

AuthorityEffect: None.
"""

from __future__ import annotations

import os
import pytest

import omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.rules  # noqa: F401
from omega_engine_applications.omega_codex_apps.codex_papers.domain.rop.result import Err, Ok, Refusal
from omega_engine_applications.omega_codex_apps.codex_papers.domain.rules import ports
from omega_engine_applications.omega_codex_apps.codex_papers.domain.rules.base_rule import PaperContext
from omega_engine_applications.omega_codex_apps.codex_papers.domain.rules.packaging_rules import ManifestBijectionRule
from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.rules.rust_paper_rules import (
    RustPaperRules,
    package_wire,
    python_syntax_facts,
)
from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.rules.symbol_game_host import HOST_VARIABLE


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


@pytest.mark.skipif(
    not os.environ.get(HOST_VARIABLE),
    reason="Prebuilt Anomalon engine (OMEGA_SYMBOL_GAME_HOST) is required",
)
def test_large_package_travels_through_the_bound_file() -> None:
    big = PaperContext.from_dict({"README.md": "word " * 40_000})
    result = ManifestBijectionRule().evaluate(big)
    assert not result.passed


def test_large_package_uses_file_action_with_mock_host() -> None:
    class _RecordingHost:
        def __init__(self) -> None:
            self.calls: list[tuple[str, str, int]] = []

        def invoke_runtime_with_file(self, action: str, payload: object, *, file_action: str) -> object:
            self.calls.append((action, file_action, len(str(payload))))
            return Ok(
                {
                    "success": True,
                    "result": {
                        "results": [
                            {"rule_id": "R_MANIFEST_BIJECTION", "passed": False, "evidence": "missing manifest"}
                        ]
                    },
                }
            )

    host = _RecordingHost()
    big = PaperContext.from_dict({"README.md": "word " * 40_000})
    records = RustPaperRules(host).evaluate(big, ["R_MANIFEST_BIJECTION"])
    assert len(host.calls) == 1
    assert host.calls[0][0] == "paper_rules_evaluate"
    assert host.calls[0][1] == "paper_rules_evaluate_file"
    assert host.calls[0][2] > 65_536
    assert records[0]["passed"] is False
