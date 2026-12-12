from __future__ import annotations

import pytest

from omega_engine_governance.domain.swarm_control.semantic_contract import (
    SemanticContract,
)
from omega_engine_governance.domain.swarm_control.evidence_status import (
    EvidenceStatus,
)
from omega_engine_governance.domain.swarm_control.authority_effect_v1 import (
    AuthorityEffectV1,
)
from omega_engine_governance.domain.swarm_control.authority_fence_error import (
    AuthorityFenceError,
)
from omega_engine_governance.domain.swarm_control.window_declaration import (
    WindowDeclaration,
)

def test_illegal_authority_fails():
    with pytest.raises(AuthorityFenceError) as e:
        WindowDeclaration.create("w", "Approved")
    assert "ILLEGAL_AUTHORITY_EFFECT" in e.value.residual

def test_none_ok():
    w = WindowDeclaration.create("w", "None")
    assert w.authority_effect is AuthorityEffectV1.NONE
    s = SemanticContract.create("c1", "None")
    assert s.authority_effect is AuthorityEffectV1.NONE

def test_bare_certified_fails():
    with pytest.raises(AuthorityFenceError) as e:
        SemanticContract.create("c1", "Certified")
    assert e.value.residual.startswith("ILLEGAL_AUTHORITY_EFFECT")

def test_direct_construction_also_fenced():
    """P1: WindowDeclaration(\"x\", \"Certified\") must not bypass .create()."""
    with pytest.raises(AuthorityFenceError) as e:
        WindowDeclaration("x", "Certified")
    assert e.value.residual.startswith("ILLEGAL_AUTHORITY_EFFECT")
    with pytest.raises(AuthorityFenceError):
        SemanticContract("c1", "Approved")

@pytest.mark.parametrize("legacy", ["Refused", "Uncertified", "Certified"])
def test_terminal_and_evidence_words_are_not_authority(legacy: str):
    with pytest.raises(AuthorityFenceError):
        WindowDeclaration.create("w", legacy)

def test_foreign_status_enum_and_string_subclass_are_refused():
    class StringSubclass(str):
        pass

    with pytest.raises(AuthorityFenceError):
        WindowDeclaration.create("w", EvidenceStatus.MISSING)
    with pytest.raises(AuthorityFenceError):
        WindowDeclaration.create("w", StringSubclass("None"))
