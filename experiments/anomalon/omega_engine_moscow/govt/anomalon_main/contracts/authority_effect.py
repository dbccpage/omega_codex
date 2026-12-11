"""The canonical authority ladder, and a parser for how contracts spell it.

Why this module exists
----------------------
An audit of every ``*.contract.yaml`` in the corpus found ``authority_effect``
spelled eight different ways for what is really five concepts::

    643  'none'                    99  'None'                63  (absent/null)
     37  'evidence_only'            3  'fact_only'
      3  'requests_decision'        1  'StateTransition'      1  'authorizes_transition'

The kernel ladder (``higher_operad.model.AuthorityEffect``) uses PascalCase:
``None``, ``EvidenceOnly``, ``FactOnly``, ``StateTransition``. So the corpus and
the kernel disagree about the spelling of the single most load-bearing field in
the governance system.

That is not cosmetic. ``certificate_promotion.evaluate_certificate_promotion``
compared against lowercase ``"none"`` only, so the 99 contracts using the
*kernel-correct* ``None`` fell through to ``REQUIRES_HUMAN_AUTHORITY`` instead
of ``EVIDENCE_ONLY``. The firewall held -- both verdicts carry
``authority_granted == False`` -- which is exactly why nobody noticed: it failed
in the safe direction for a long time.

The fix normalizes at the boundary rather than rewriting 643 files. Sweeping the
corpus unreviewed is how this repository previously poisoned a shipped Lean
receipt (see the markdownlint note in CLAUDE.md). Once every reader parses
through here, corpus casing is cosmetic and can be normalized later under
review.

What is deliberately NOT unified
--------------------------------
``requests_decision`` is not a rung. It appears on policy, meta-judgment and
terminal-mapper contracts and means "this component asks an authority to
decide", which is a different axis from "this component has effect X". Mapping
it onto the ladder -- at any rung -- would be smuggling: it would either grant a
component an effect it does not have, or silently record a decision request as
an absence of effect. It parses to its own value and callers must handle it.

AuthorityEffect: None.
"""

from __future__ import annotations

from enum import Enum
from typing import Any

__all__ = [
    "AuthorityRung",
    "AuthorityEffectValue",
    "LADDER_ORDER",
    "parse_authority_effect",
    "is_ladder_rung",
    "rung_at_or_below",
]


class AuthorityRung(str, Enum):
    """The kernel ladder. Spelling here is canonical and matches the kernel."""

    NONE = "None"
    EVIDENCE_ONLY = "EvidenceOnly"
    FACT_ONLY = "FactOnly"
    STATE_TRANSITION = "StateTransition"


class AuthorityEffectValue(str, Enum):
    """Everything a contract's ``authority_effect`` may legitimately say.

    A superset of :class:`AuthorityRung`, because the corpus carries one value
    that is not an effect at all.
    """

    NONE = "None"
    EVIDENCE_ONLY = "EvidenceOnly"
    FACT_ONLY = "FactOnly"
    STATE_TRANSITION = "StateTransition"

    #: Not a rung. "This component asks an authority to decide."
    REQUESTS_DECISION = "RequestsDecision"


#: Ascending strength. ``RequestsDecision`` is absent on purpose: it does not
#: compare with the rungs, and any code that tries to order it against them has
#: confused an effect with a request.
LADDER_ORDER: tuple[AuthorityRung, ...] = (
    AuthorityRung.NONE,
    AuthorityRung.EVIDENCE_ONLY,
    AuthorityRung.FACT_ONLY,
    AuthorityRung.STATE_TRANSITION,
)

# Every spelling observed in the corpus, mapped to its canonical value. New
# spellings are refused rather than guessed: a typo must not silently become
# `None` and thereby read as "carries no authority".
_SPELLINGS: dict[str, AuthorityEffectValue] = {
    "none": AuthorityEffectValue.NONE,
    "evidence_only": AuthorityEffectValue.EVIDENCE_ONLY,
    "evidenceonly": AuthorityEffectValue.EVIDENCE_ONLY,
    "fact_only": AuthorityEffectValue.FACT_ONLY,
    "factonly": AuthorityEffectValue.FACT_ONLY,
    "statetransition": AuthorityEffectValue.STATE_TRANSITION,
    "state_transition": AuthorityEffectValue.STATE_TRANSITION,
    # A lift licence authorizing one typed transition carries transition
    # authority; this is the same rung under an older name.
    "authorizes_transition": AuthorityEffectValue.STATE_TRANSITION,
    "requests_decision": AuthorityEffectValue.REQUESTS_DECISION,
    "requestsdecision": AuthorityEffectValue.REQUESTS_DECISION,
}


class UnknownAuthorityEffect(ValueError):
    """Refused rather than defaulted.

    Defaulting an unrecognised spelling to ``None`` would make a typo read as
    "carries no authority", which is the most dangerous possible direction for
    this particular field to fail in.
    """


def parse_authority_effect(value: Any) -> AuthorityEffectValue:
    """Normalize a contract's declared ``authority_effect``.

    An absent or null value means ``None``: the corpus uses omission to mean
    "no authority", and 63 contracts rely on it. Anything present but
    unrecognised raises rather than defaulting.
    """
    if value is None:
        return AuthorityEffectValue.NONE
    if not isinstance(value, str):
        raise UnknownAuthorityEffect(f"authority_effect must be a string or absent, got {value!r}")

    key = value.strip().lower()
    if not key:
        raise UnknownAuthorityEffect("authority_effect must not be an empty string")
    try:
        return _SPELLINGS[key]
    except KeyError:
        raise UnknownAuthorityEffect(f"unrecognised authority_effect {value!r}") from None


def is_ladder_rung(value: AuthorityEffectValue) -> bool:
    """Whether this value is an effect that can be ordered against others."""
    return value is not AuthorityEffectValue.REQUESTS_DECISION


def rung_at_or_below(value: AuthorityEffectValue, ceiling: AuthorityRung) -> bool:
    """Whether an effect is within a declared ceiling.

    Raises for ``RequestsDecision``: it has no position on the ladder, and
    answering True or False would both be wrong.
    """
    if not is_ladder_rung(value):
        raise UnknownAuthorityEffect(
            "RequestsDecision is not a ladder rung and cannot be compared to a ceiling"
        )
    rung = AuthorityRung(value.value)
    return LADDER_ORDER.index(rung) <= LADDER_ORDER.index(ceiling)
