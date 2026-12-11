"""Declared Choice, Never Forced (DCNF) — the invariant of the reasoning upgrade.

Every branch selection and every lift is a *declared choice* (kind ``chosen``)
or a *declared construction* (kind ``constructed``). It is emitted at
REPRESENTATION grade, never at DERIVATION or above, and it is never described
with a guarded word ("forced", "minimal", "canonical", ...) unless a scope is
declared. A violation is refused by name; it is never silently downgraded.

This module adds no authority: it is a checker over records the drivers emit.
See specs/SPEC_reasoning_upgrade.md §3.
"""

from __future__ import annotations

import re
import unicodedata

from .grades import Grade
from .refusal import GUARDED_LEXEMES

KINDS: tuple[str, ...] = ("chosen", "constructed")

# Characters that can split a word without showing a gap: format characters (zero-
# width joiners), combining marks, controls other than ASCII whitespace, and the
# line and paragraph separators. They are dropped before tokenizing.
_INVISIBLE = frozenset({"Cf", "Mn", "Me", "Cc", "Zl", "Zp"})
_ASCII_SPACE = frozenset(" \t\n\r\x0b\x0c")


def _normalized_words(text: str) -> list[str]:
    """NFKC-fold, drop invisible word-splitters, refuse non-ASCII letters."""
    folded = "".join(
        ch
        for ch in unicodedata.normalize("NFKC", text)
        if ch in _ASCII_SPACE or unicodedata.category(ch) not in _INVISIBLE
    )
    if any(ch.isalpha() and not ch.isascii() for ch in folded):
        raise DCNFViolation(
            "A3: justification must be ASCII after NFKC; a look-alike letter could hide a guarded word"
        )
    return re.findall(r"[a-z]+", folded.lower())


class DCNFViolation(ValueError):
    """A declared choice or construction violated DCNF; the message names the contract."""


def check_kind_and_grade(kind: str, grade: Grade, justification: str, scope: str) -> None:
    """Refuse a record that claims more than a declared choice may claim."""
    if kind not in KINDS:
        raise DCNFViolation(f"DCNF: kind must be one of {KINDS}, got {kind!r}")
    if int(grade) > int(Grade.REPRESENTATION):
        raise DCNFViolation(
            f"A3: a declared {kind} may not be emitted above REPRESENTATION; got {grade.name}"
        )
    scoped = bool(scope.strip())
    for word in _normalized_words(justification):
        if not scoped and word in GUARDED_LEXEMES:
            raise DCNFViolation(
                f"A3: guarded word {word!r} in justification without a declared scope"
            )


def census_ok(explored: int, pruned: int, open_: int, tie_size: int) -> None:
    """A5: every retained branch is accounted for; pruning is never silent."""
    if min(explored, pruned, open_, tie_size) < 0:
        raise DCNFViolation("A5: branch census counts must be non-negative")
    if explored + pruned + open_ != tie_size:
        raise DCNFViolation(
            "A5: branch census explored(%d)+pruned(%d)+open(%d) != tie_set(%d); "
            "a retained branch was dropped silently" % (explored, pruned, open_, tie_size)
        )
