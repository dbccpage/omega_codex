"""
Strict JSON intake and canonical bytes for GAP-007 tapes and receipts.

Parsing refuses duplicate keys, non-finite numbers, lone surrogates, oversize or
over-deep input, and anything that is not a JSON object. Canonical bytes admit only
None, bool, int (|n| < 2**53), str, list and dict with str keys; floats, tuples, sets
and Fractions are refused so that two different Python values never share a hash.
Rationals travel as "n/d" strings.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import re
from typing import Any

MAX_TEXT_BYTES = 64 * 1024
MAX_DEPTH = 32
MAX_SAFE_INT = 2**53 - 1

# A fenced block is ``` ... ``` whose body holds no run of three backticks. Each body
# character matches exactly one alternative, so matching stays linear; the earlier
# ``\s*([\s\S]*?)\s*`` form backtracked cubically on an unclosed fence followed by
# whitespace.
_FENCE = re.compile(r"```((?:[^`]|`(?!``))*)```")
_LANG_TAG = re.compile(r"(?i)json(?=\s|$)")
_SURROGATE = re.compile(r"[\ud800-\udfff]")
MAX_DETAIL = 120

# Codes for a well-formed JSON object outside the canonical schema, as opposed to
# text that is not one JSON object at all.
SCHEMA_CODES = frozenset(
    {"PAYLOAD_NOT_OBJECT", "NON_CANONICAL_TYPE", "NON_STRING_KEY", "INT_OUT_OF_RANGE"}
)


class StrictJSONError(ValueError):
    """Input refused by the strict parser or the canonical encoder; ``code`` names why."""

    def __init__(self, code: str, detail: str = "") -> None:
        super().__init__(f"{code}: {detail}" if detail else code)
        self.code = code


def _pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    seen: set[str] = set()
    duplicates: set[str] = set()
    for k, _ in pairs:
        if k in seen:
            duplicates.add(k)
        seen.add(k)
    if duplicates:
        raise StrictJSONError("DUPLICATE_KEY", repr(sorted(duplicates))[:MAX_DETAIL])
    return dict(pairs)


def _non_finite(name: str) -> Any:
    raise StrictJSONError("NON_FINITE_NUMBER", name)


def _has_lone_surrogate(s: str) -> bool:
    return not s.isascii() and _SURROGATE.search(s) is not None


def check_canonical(obj: Any, depth: int = 0) -> None:
    """Raise StrictJSONError unless ``obj`` is inside the canonical value space."""
    if depth > MAX_DEPTH:
        raise StrictJSONError("TOO_DEEP", f"depth > {MAX_DEPTH}")
    t = type(obj)
    if obj is None or t is bool:
        return
    if t is int:
        if abs(obj) > MAX_SAFE_INT:
            raise StrictJSONError("INT_OUT_OF_RANGE", str(obj)[:32])
        return
    if t is str:
        if _has_lone_surrogate(obj):
            raise StrictJSONError("LONE_SURROGATE")
        return
    if t is list:
        for item in obj:
            check_canonical(item, depth + 1)
        return
    if t is dict:
        for k, v in obj.items():
            if type(k) is not str:
                raise StrictJSONError("NON_STRING_KEY", repr(k)[:32])
            if _has_lone_surrogate(k):
                raise StrictJSONError("LONE_SURROGATE")
            check_canonical(v, depth + 1)
        return
    raise StrictJSONError("NON_CANONICAL_TYPE", t.__name__)


def canonical_bytes(obj: Any) -> bytes:
    check_canonical(obj)
    return json.dumps(
        obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False
    ).encode("ascii")


def canonical_digest(obj: Any) -> str:
    return hashlib.sha256(canonical_bytes(obj)).hexdigest()


def canonical_copy(obj: Any) -> Any:
    """A deep copy that shares no mutable object with ``obj``."""
    return json.loads(canonical_bytes(obj))


def extract_json_text(text: Any) -> str:
    """Return the JSON body: one fenced block, or the whole text. Decoys are refused."""
    if type(text) is not str:
        raise StrictJSONError("NOT_TEXT", type(text).__name__)
    if len(text.encode("utf-8", "surrogatepass")) > MAX_TEXT_BYTES:
        raise StrictJSONError("TOO_LARGE", f"> {MAX_TEXT_BYTES} bytes")
    # The whole text is recorded in receipts, so a lone surrogate anywhere (not only
    # inside the JSON body) would make every later receipt unencodable.
    if _has_lone_surrogate(text):
        raise StrictJSONError("LONE_SURROGATE", "in model text")
    text = text.lstrip("\ufeff")
    fences = _FENCE.findall(text)
    if len(fences) > 1:
        raise StrictJSONError("AMBIGUOUS_FENCES", f"{len(fences)} fenced blocks")
    if fences:
        outside = _FENCE.sub("", text)
        if "{" in outside or "}" in outside or "```" in outside:
            raise StrictJSONError("AMBIGUOUS_BODY", "JSON-like text outside the fence")
        body = fences[0].strip()
        tag = _LANG_TAG.match(body)
        return body[tag.end() :].strip() if tag else body
    if "```" in text:
        raise StrictJSONError("UNCLOSED_FENCE", "an opening fence without a closing fence")
    return text.strip()


def parse_object(text: Any) -> dict[str, Any]:
    """Strictly parse model text into a JSON object inside the canonical value space."""
    body = extract_json_text(text)
    try:
        obj = json.loads(body, object_pairs_hook=_pairs, parse_constant=_non_finite)
    except StrictJSONError:
        raise
    except RecursionError as exc:
        raise StrictJSONError("TOO_DEEP", "parser recursion") from exc
    except ValueError as exc:
        raise StrictJSONError("MALFORMED_JSON", str(exc)[:MAX_DETAIL]) from exc
    if type(obj) is not dict:
        raise StrictJSONError("NOT_AN_OBJECT", type(obj).__name__)
    if type(obj.get("payload", {})) is not dict:
        raise StrictJSONError("PAYLOAD_NOT_OBJECT", type(obj.get("payload")).__name__)
    check_canonical(obj)
    return obj
