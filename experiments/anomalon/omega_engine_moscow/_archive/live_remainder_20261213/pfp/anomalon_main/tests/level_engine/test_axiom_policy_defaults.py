"""Standard foundation defaults do not inherit Genesis's constructive policy.

AuthorityEffect: None.
"""

from __future__ import annotations

import subprocess
import sys

import pytest

from omega_engine_pfp.infrastructure.level_engine.host import lean_audit
from omega_engine_pfp import ffi
from omega_engine_pfp.domain.lean_bridge.models import LeanVerificationRequest
from omega_engine_pfp.infrastructure.reach.receipt import ALLOWED_AXIOMS_DEFAULT

STANDARD = {"propext", "Quot.sound", "Classical.choice"}


def test_level_engine_audit_uses_standard_foundations() -> None:
    assert lean_audit.POLICY == STANDARD


def test_level_engine_components_accept_choice_but_not_custom_axioms() -> None:
    # The research adapter binds a resource context at import; isolate that
    # process-wide binding rather than leaking test roots to another test.
    script = """
from omega_engine_pfp.infrastructure.level_engine.context import installed_context
from omega_engine_pfp.infrastructure.level_engine.host.context import configure_context
configure_context(installed_context())
from omega_engine_pfp.infrastructure.level_engine.host.research_engine import components
assert components.POLICY == {"propext", "Quot.sound", "Classical.choice"}
assert components.within_policy({"Checked.theorem": ("Classical.choice",)}, "Checked.theorem")
assert not components.within_policy({"Checked.theorem": ("sorryAx",)}, "Checked.theorem")
assert not components.within_policy({"Checked.theorem": ("Custom.injected",)}, "Checked.theorem")
assert not components.within_policy({}, "Missing.theorem")
"""
    result = subprocess.run([sys.executable, "-B", "-c", script], capture_output=True, text=True,
                            encoding="utf-8", check=False)
    assert result.returncode == 0, result.stdout + result.stderr


def test_bridge_request_defaults_to_standard_foundations() -> None:
    request = LeanVerificationRequest("package", "leanprover/lean4:v4.35.0", ())
    assert set(request.axiom_policy) == STANDARD


def test_reach_default_allows_standard_foundations() -> None:
    assert set(ALLOWED_AXIOMS_DEFAULT) == STANDARD


@pytest.mark.parametrize("policy", [None, (), ("propext",)])
def test_native_adapter_default_and_explicit_policy_are_distinct(
    monkeypatch: pytest.MonkeyPatch, policy: tuple[str, ...] | None,
) -> None:
    host = object.__new__(ffi.RustSymbolGameHost)
    calls = []
    marker = object()

    def capture(action, payload):
        calls.append((action, payload))
        return marker

    monkeypatch.setattr(host, "invoke_runtime", capture)
    assert host.lean_audit_report("'Checked.theorem' depends on axioms: [Classical.choice]", policy=policy) is marker
    assert calls[0][0] == "lean_audit_report"
    assert set(calls[0][1]["policy"]) == (STANDARD if policy is None else set(policy))
