"""Spine unit tests — AuthorityEffect None by default."""

from __future__ import annotations

import pytest

from omega_engine_spine.kinds import AuthorityKind, Grade, TransitionEffect
from omega_engine_spine.levels import (
    get_level,
    kind_allowed_at_level,
    load_level_registry,
)
from omega_engine_spine.pipeline import (
    IdentityOperator,
    OmegaEnginePipeline,
    SimpleRepresentation,
)
from omega_engine_spine.transition import (
    ComposeError,
    RoleIds,
    TransitionRecord,
    compose_none,
)


def test_registry_loads_v1():
    data = load_level_registry()
    assert data["schema_version"] == "representation_level_registry.v1"
    assert data["authority_effect"] == "None"
    foc = get_level("FOC")
    assert AuthorityKind.EVALUATE in foc.admitted_kinds
    assert not kind_allowed_at_level("FOC", AuthorityKind.ACT)


def test_transition_record_default_none():
    t = TransitionRecord.none(
        level_id="OMEGA_HOST",
        system_id="S_demo",
        kind=AuthorityKind.EVALUATE,
        scope="unit",
    )
    assert t.effect is TransitionEffect.NONE
    assert t.grade is Grade.NONE
    t.check_level_kind()


def test_promote_requires_certificate():
    with pytest.raises(ValueError, match="certificate"):
        TransitionRecord(
            level_id="OMEGA_HOST",
            system_id="S",
            kind=AuthorityKind.ACT,
            scope="prod",
            effect=TransitionEffect.PROMOTE,
            grade=Grade.PROMOTED,
            certificate_id=None,
        )


def test_compose_none_preserves_grade():
    a = TransitionRecord.none(
        level_id="OMEGA_HOST",
        system_id="S",
        kind=AuthorityKind.EVALUATE,
        scope="u",
        witness_ids=("w1",),
    )
    b = TransitionRecord.none(
        level_id="OMEGA_HOST",
        system_id="S",
        kind=AuthorityKind.EVALUATE,
        scope="u",
        witness_ids=("w2",),
    )
    c = compose_none(a, b)
    assert c.effect is TransitionEffect.NONE
    assert c.grade is Grade.NONE
    assert c.witness_ids == ("w1", "w2")


def test_compose_none_rejects_promote():
    a = TransitionRecord.none(
        level_id="GTLA",
        system_id="S",
        kind=AuthorityKind.ACT,
        scope="u",
    )
    b = TransitionRecord(
        level_id="GTLA",
        system_id="S",
        kind=AuthorityKind.ACT,
        scope="u",
        effect=TransitionEffect.PROMOTE,
        grade=Grade.PROMOTED,
        certificate_id="cert-1",
        role_ids=RoleIds("p", "e", "a"),
    )
    with pytest.raises(ComposeError):
        compose_none(a, b)


def test_foc_refuses_act_kind():
    t = TransitionRecord.none(
        level_id="FOC",
        system_id="S",
        kind=AuthorityKind.ACT,
        scope="u",
    )
    with pytest.raises(PermissionError):
        t.check_level_kind()


def test_pipeline_identity_two_steps():
    pipe = OmegaEnginePipeline(
        operators=[IdentityOperator("diag"), IdentityOperator("repair")]
    )
    src = SimpleRepresentation("rep-1", level="OMEGA_HOST", payload="hello")
    out, recs = pipe.run(src, system_id="S_demo", scope="prompt-demo")
    assert out.representation_id() == "rep-1"
    assert len(recs) == 2
    assert all(r.effect is TransitionEffect.NONE for r in recs)


def test_high_assurance_role_policy():
    roles = RoleIds("alice", "bob", "carol")
    assert roles.pairwise_distinct_high_assurance()
    assert not RoleIds("alice", "bob", "alice").pairwise_distinct_high_assurance()
