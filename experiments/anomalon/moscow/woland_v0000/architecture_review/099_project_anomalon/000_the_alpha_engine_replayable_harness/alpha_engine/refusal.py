"""Refusal discipline — exact scope, no guess."""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class Obstruction:
    scope: str
    needed: str
    not_this: str

    def as_terminal(self) -> str:
        return f"NO_{self.scope}: needed={self.needed}; not_this={self.not_this}"


GUARDED_WORDS = ("forced", "minimal", "free", "canonical", "equivalent", "universal", "complete")

# Each guarded word with the forms that carry the same claim. The one table serves
# guarded_word_ok and the DCNF checker. Forms that make a different claim stay
# unguarded: "minima"/"minimum" (a retained minimum is not minimality of a
# construction), "completed", "freedom".
GUARDED_FORMS: dict[str, frozenset[str]] = {
    "forced": frozenset({"forced", "forcing", "forcedly"}),
    "minimal": frozenset({"minimal", "minimally", "minimality"}),
    "free": frozenset({"free", "freely", "freeness"}),
    "canonical": frozenset({"canonical", "canonically", "canonicity"}),
    "equivalent": frozenset({"equivalent", "equivalently", "equivalence", "equivalences"}),
    "universal": frozenset({"universal", "universally", "universality"}),
    "complete": frozenset({"complete", "completely", "completeness"}),
}
GUARDED_LEXEMES: frozenset[str] = frozenset().union(*GUARDED_FORMS.values())


def guarded_word_ok(word: str, has_proof_or_scope: bool) -> bool:
    if word.lower() not in GUARDED_LEXEMES:
        return True
    return has_proof_or_scope
