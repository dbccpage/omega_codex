"""Deterministic JSON canonicalization, strict exact typing, AST float gate, and claim hygiene.

AuthorityEffect: None.
"""

from __future__ import annotations

import ast
import hashlib
import json
import re
from pathlib import Path
from typing import Any

FORBIDDEN_HYPE_WORDS: tuple[str, ...] = (
    "proves",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
)


def object_without_duplicates(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    """Reject duplicate JSON object keys rather than silently overwriting."""
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def load_json_strict(path: Path) -> Any:
    """Parse JSON file rejecting duplicate keys and NaN/Infinity."""
    return parse_json_strict_bytes(path.read_bytes())


def parse_json_strict_bytes(raw: bytes) -> Any:
    """Parse raw UTF-8 JSON bytes strictly without coercions."""
    return json.loads(
        raw.decode("utf-8"),
        object_pairs_hook=object_without_duplicates,
        parse_constant=_reject_json_constant,
    )


def _reject_json_constant(val: str) -> Any:
    raise ValueError(f"forbidden JSON non-finite constant: {val!r}")


def canonical_json_bytes(obj: Any) -> bytes:
    """Encode an object deterministically as sorted canonical UTF-8 bytes without NaN."""
    return json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
        allow_nan=False,
    ).encode("utf-8")


def sha256_bytes(data: bytes) -> str:
    """Return lowercase sha256:<64-hex> digest."""
    return "sha256:" + hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    """Stream-hash a file without loading unnecessary copies."""
    h = hashlib.sha256()
    with path.open("rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    return "sha256:" + h.hexdigest()


def is_exact_bool(val: Any) -> bool:
    """Strict bool check avoiding Python's bool-is-subclass-of-int trap."""
    return type(val) is bool


def is_exact_int(val: Any) -> bool:
    """Strict int check rejecting booleans (`type(True) is bool`, not `int`)."""
    return type(val) is int


def extract_json_payload(raw_text: str) -> Any:
    """Extract and strictly parse one JSON object from model output (stripping markdown fences only)."""
    cleaned = raw_text.strip()
    if cleaned.startswith("```"):
        lines = cleaned.splitlines()
        if lines and lines[0].startswith("```"):
            lines = lines[1:]
        if lines and lines[-1].strip() == "```":
            lines = lines[:-1]
        cleaned = "\n".join(lines).strip()
    return json.loads(
        cleaned,
        object_pairs_hook=object_without_duplicates,
        parse_constant=_reject_json_constant,
    )


def find_hype_words(text: str) -> list[tuple[int, str, str]]:
    """Return list of (1-based line_number, word, line_text) for any forbidden hype word."""
    hits: list[tuple[int, str, str]] = []
    patterns = [(w, re.compile(r"\b" + re.escape(w) + r"\b", re.IGNORECASE)) for w in FORBIDDEN_HYPE_WORDS]
    for idx, line in enumerate(text.splitlines(), start=1):
        for word, pat in patterns:
            if pat.search(line):
                hits.append((idx, word, line.strip()[:140]))
    return hits


def check_zero_float_ast(py_path: Path) -> list[str]:
    """Scan Python source AST for float literals or float()/round() calls in exact host code."""
    tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
    violations: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"line {node.lineno}: float constant {node.value!r}")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "round"):
            violations.append(f"line {node.lineno}: call to {node.func.id}()")
    return violations

