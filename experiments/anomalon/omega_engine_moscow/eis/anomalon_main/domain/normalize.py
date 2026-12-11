"""Deterministic Signal-1 normalization for candidate code and fixtures (no model call).

A DIAGNOSTIC_OR_NORMALIZE disposition means a rule matched but no host
check failed. For formatting drift the host can often repair the candidate
itself, at zero model cost, if the repair provably does not change what the
code means. This module provides value-preserving normalizers.

Each step is applied only if it is value-preserving in a checkable sense:
* strip_bom, crlf_to_lf: byte-level, applied before parsing.
* unwrap_markdown_fence: removes one outer ```python ... ``` wrapper.
  The fence is not Python, so there is no AST to compare; the step is
  taken only when the original does not parse and the unwrapped body does.
* strip_trailing_whitespace: taken only when the code parses both before
  and after and ast.dump is identical.
"""
from __future__ import annotations

import ast
import hashlib
import re
from dataclasses import dataclass, field

_FENCE = re.compile(r"\A\s*```[A-Za-z0-9_+-]*[ \t]*\n(?P<body>.*?)\n```[ \t]*\s*\Z", re.S)

NORMALIZER_VERSION = "v1_strip_bom:crlf_to_lf:unwrap_fence:strip_trailing_whitespace"
NORMALIZER_VERSION_HASH = hashlib.sha256(NORMALIZER_VERSION.encode("ascii")).hexdigest()[:16]


@dataclass(frozen=True)
class Normalized:
    text: str
    steps: tuple[str, ...] = ()
    refused: tuple[str, ...] = field(default_factory=tuple)

    @property
    def parses(self) -> bool:
        return _parse(self.text) is not None


def _parse(text: str) -> ast.AST | None:
    try:
        return ast.parse(text)
    except (SyntaxError, ValueError):
        return None


def normalize_text(text: str) -> str:
    """Apply generic value-preserving surface normalization (BOM, CRLF, outer fence)."""
    if not isinstance(text, str):
        raise TypeError("candidate text must be str")
    if text.startswith("\ufeff"):
        text = text[1:]
    if "\r\n" in text or "\r" in text:
        text = text.replace("\r\n", "\n").replace("\r", "\n")
    m = _FENCE.match(text)
    if m:
        text = m.group("body") + "\n"
    return text


def normalize_python(text: str) -> Normalized:
    """Apply value-preserving steps; return the text and what was done."""
    if not isinstance(text, str):
        raise TypeError("candidate text must be str")
    steps: list[str] = []
    refused: list[str] = []
    if text.startswith("\ufeff"):
        text = text[1:]
        steps.append("strip_bom")
    if "\r\n" in text or "\r" in text:
        text = text.replace("\r\n", "\n").replace("\r", "\n")
        steps.append("crlf_to_lf")
    if _parse(text) is None:
        m = _FENCE.match(text)
        if m and _parse(m.group("body")) is not None:
            text = m.group("body") + "\n"
            steps.append("unwrap_markdown_fence")
    before = _parse(text)
    stripped = "\n".join(line.rstrip(" \t") for line in text.split("\n"))
    if stripped != text:
        after = _parse(stripped)
        if before is not None and after is not None and ast.dump(before) == ast.dump(after):
            text = stripped
            steps.append("strip_trailing_whitespace")
        else:
            refused.append("NORMALIZATION_NOT_VALUE_PRESERVING:strip_trailing_whitespace")
    return Normalized(text, tuple(steps), tuple(refused))


__all__ = [
    "NORMALIZER_VERSION",
    "NORMALIZER_VERSION_HASH",
    "Normalized",
    "normalize_python",
    "normalize_text",
]
