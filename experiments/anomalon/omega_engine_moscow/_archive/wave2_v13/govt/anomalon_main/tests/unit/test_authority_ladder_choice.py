"""D-4 ladder alignment and the selected contract root. AuthorityEffect: None."""

import pytest

from omega_engine_governance.contracts import AuthorityEffect
from omega_engine_governance.contracts.authority_effect import (
    _SPELLINGS,
    AuthorityEffectValue,
    UnknownAuthorityEffect,
    parse_authority_effect,
)
from omega_engine_governance.contracts.authority_ladder_choice import (
    CANONICAL_CONTRACT_ROOT,
    REFUSED_SPELLINGS,
    to_canonical,
)
from omega_engine_governance.contracts.contract_corpus import FILE_V1_AUTHORITY_EFFECTS


def test_second_enum_agrees_with_ladder():
    assert {member: to_canonical(member) for member in AuthorityEffect} == {
        AuthorityEffect.None_: AuthorityEffectValue.NONE,
        AuthorityEffect.EvidenceOnly: AuthorityEffectValue.EVIDENCE_ONLY,
        AuthorityEffect.FactOnly: AuthorityEffectValue.FACT_ONLY,
        AuthorityEffect.RequiresEvaluator: AuthorityEffectValue.REQUESTS_DECISION,
        AuthorityEffect.RequestsDecision: AuthorityEffectValue.REQUESTS_DECISION,
        AuthorityEffect.AuthorizesTransition: AuthorityEffectValue.STATE_TRANSITION,
        AuthorityEffect.StateTransition: AuthorityEffectValue.STATE_TRANSITION,
    }


@pytest.mark.parametrize("spelling", ["sovereign", "diagnostic_only", "Sovereign"])
def test_refused_spellings_are_refused_by_the_parser(spelling):
    with pytest.raises(UnknownAuthorityEffect):
        parse_authority_effect(spelling)


def test_no_member_is_certified_by_default():
    assert not hasattr(AuthorityEffect, "is_certified")


def test_disagreement_is_exact():
    assert FILE_V1_AUTHORITY_EFFECTS - _SPELLINGS.keys() == {
        "diagnostic_only",
        "requires_evaluator",
    }
    assert REFUSED_SPELLINGS == frozenset({"sovereign", "diagnostic_only"})


def test_selected_root_is_recorded():
    assert CANONICAL_CONTRACT_ROOT == "omega_engine_governance/contracts/contract_governance"


def test_nonmember_is_refused():
    with pytest.raises(TypeError):
        to_canonical("none")


def test_divergence_report_measures_chosen_root():
    from pathlib import Path

    from omega_engine_governance.contracts import corpus_divergence_report

    repo_root = Path(__file__).resolve().parents[3]
    assert corpus_divergence_report.CANON_CORPUS == repo_root / CANONICAL_CONTRACT_ROOT
