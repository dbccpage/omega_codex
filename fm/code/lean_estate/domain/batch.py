"""Digestion batch rules: dependency closure and source-level declaration statements.

A *statement fingerprint* is the SHA-256 of the text between a declaration's name and its
``:=`` (comments removed, whitespace collapsed). Two equal fingerprints are a candidate
relationship from source text only: the same text can mean different things under
different namespaces or imports. Nothing here is verification.
"""
from __future__ import annotations

import hashlib
import re

BATCH_MIN = 50
BATCH_MAX = 100
SCHEMA_BATCH = "lean_digestion_batch_v1"
MIN_STATEMENT_CHARS = 60
MIN_NAME_CHARS = 16

_LINE_COMMENT = re.compile(r"--[^\n]*")
_BLOCK_COMMENT = re.compile(r"/-(?:(?!/-|-/).)*-/", re.DOTALL)
_DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:protected|private|noncomputable|public|nonrec)\s+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+([^\s({\[:]+)",
    re.MULTILINE,
)


def strip_comments(text: str) -> str:
    previous = None
    while previous != text:
        previous, text = text, _BLOCK_COMMENT.sub(" ", text)
    return _LINE_COMMENT.sub("", text)


def declarations(text: str):
    """Yield ``(kind, name, fingerprint or None)``. Fingerprint only for proof-bearing kinds."""
    code = strip_comments(text)
    matches = list(_DECL.finditer(code))
    for index, match in enumerate(matches):
        kind, name = match.group(1), match.group(2)
        end = matches[index + 1].start() if index + 1 < len(matches) else len(code)
        body = code[match.end():end]
        cut = body.find(":=")
        fingerprint = None
        if kind in {"theorem", "lemma"} and cut > 0:
            statement = " ".join(body[:cut].split())
            if len(statement) >= MIN_STATEMENT_CHARS:
                fingerprint = hashlib.sha256(statement.encode("utf-8")).hexdigest()
        yield kind, name, fingerprint


def dependency_closure(seeds: list[str], direct) -> tuple[list[str], list[str], list[str]]:
    """Internal closure of ``seeds``.

    ``direct(path) -> (internal_paths, external_modules, ambiguous_modules)``.
    Returns ``(closure_beyond_seeds, external_modules, ambiguous_modules)``, sorted.
    """
    seen = set(seeds)
    stack = list(seeds)
    external: set[str] = set()
    ambiguous: set[str] = set()
    while stack:
        internal, outside, unclear = direct(stack.pop())
        external.update(outside)
        ambiguous.update(unclear)
        for path in internal:
            if path not in seen:
                seen.add(path)
                stack.append(path)
    return sorted(seen - set(seeds)), sorted(external), sorted(ambiguous)


def distinctive_name(name: str) -> bool:
    """Short names (``comp``, ``map_add``) collide everywhere and say nothing."""
    return len(name) >= MIN_NAME_CHARS and "_" in name
