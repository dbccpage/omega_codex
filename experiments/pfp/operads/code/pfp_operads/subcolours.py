"""OP-18 — Day-2 subcolour refinement & 5-axis lifecycle facets.

Closes upstream claim OP-18 (OPEN in paper_claim_ledger.md):
subcolour refinement (8 settled `Base.sub` subcolours) and 5-axis
lifecycle facets, with Lean erasure preservation (see lean4/).

Upstream ground (dbccpage/omega_codex @ 467a1f5a):
  * `SETTLED_SUBCOLOURS` in experiments/pfp/operads/code/pfp_operads/colours.py
  * Day-2 spec in experiments/pfp/operads/docs/02_roadmap_v0_to_v1rc.md:
    strict `Base.sub` port parser & refinement checker
    (`OI2_PORT`, `OI5_REFINES`), Lean erasure theorems, updated
    parity vectors.
  * Falsifier: swapping two distinct subcolours of the same base
    colour must fail with `OI5_REFINES` / `COLOUR_MISMATCH`.

Exact strings and ints only; no floats. AuthorityEffect: None.
"""
from __future__ import annotations

from dataclasses import dataclass

CANONICAL_COLOURS: tuple[str, ...] = (
    "Audit", "Code", "Contract", "Diagram", "Ledger",
    "Paper", "Post", "Proof", "Receipt", "State",
)

SETTLED_SUBCOLOURS: tuple[str, ...] = (
    "Audit.hype_hits",
    "Audit.layout_findings",
    "Audit.lint_diff",
    "Audit.sfh_findings",
    "Audit.shadow_violations",
    "Audit.verdict",
    "Code.purged",
    "Ledger.source_hashes",
)

FACETS: tuple[str, ...] = (
    "Declaration", "SchemaBinding", "ExecutorBinding", "Validation", "Terms",
)


@dataclass(frozen=True)
class Refusal:
    code: str
    message: str


@dataclass(frozen=True)
class Ok:
    value: str


def parse_subcolour(raw: object) -> Ok | Refusal:
    """OI2_PORT: strict `Base.sub` port parser. No silent coercion:
    non-str, missing/extra dots, unknown base, or an unlisted
    subcolour are all refusals."""
    if type(raw) is not str:
        return Refusal("OI2_PORT",
                       f"subcolour must be a str, got {type(raw).__name__}")
    parts = raw.split(".")
    if len(parts) != 2 or not parts[0] or not parts[1]:
        return Refusal("OI2_PORT",
                       f"{raw!r} is not a strict Base.sub port")
    if parts[0] not in CANONICAL_COLOURS:
        return Refusal("OI2_PORT",
                       f"base {parts[0]!r} is outside closed C_10")
    if raw not in SETTLED_SUBCOLOURS:
        return Refusal("COLOUR_MISMATCH",
                       f"subcolour {raw!r} is not a settled subcolour")
    return Ok(raw)


def erase(subcolour: str) -> str:
    """Erasure projection: `Base.sub` -> `Base`."""
    return subcolour.split(".")[0]


def refines(subcolour: str, base: str) -> bool:
    """OI5_REFINES: a settled subcolour refines exactly its base."""
    parsed = parse_subcolour(subcolour)
    return isinstance(parsed, Ok) and erase(subcolour) == base


def check_port(expected_base: str, actual: object) -> Ok | Refusal:
    """Refinement check at a port expecting `expected_base`:
    the actual value must be a settled subcolour refining it.
    A base-only value (`"Audit"`) is an OI2_PORT refusal; a
    subcolour of another base, or an unlisted subcolour, is a
    COLOUR_MISMATCH (OI5_REFINES)."""
    parsed = parse_subcolour(actual)
    if isinstance(parsed, Refusal):
        return parsed
    if erase(parsed.value) != expected_base:
        return Refusal(
            "COLOUR_MISMATCH",
            f"OI5_REFINES: {parsed.value!r} refines "
            f"{erase(parsed.value)!r}, not {expected_base!r}")
    return Ok(parsed.value)


def check_exact_subcolour(expected: str, actual: object) -> Ok | Refusal:
    """OI5_REFINES, strict form: a port expecting the subcolour
    `expected` accepts only that subcolour. This is the falsifier:
    swapping `Audit.hype_hits` for `Audit.verdict` fails here even
    though both erase to `Audit` — erasure alone cannot tell them
    apart, so the check compares the subcolour itself."""
    parsed = parse_subcolour(actual)
    if isinstance(parsed, Refusal):
        return parsed
    if parsed.value != expected:
        return Refusal(
            "COLOUR_MISMATCH",
            f"OI5_REFINES: expected {expected!r}, got {parsed.value!r} "
            f"(both erase to {erase(parsed.value)!r})")
    return Ok(parsed.value)


def check_facets(facets: tuple[str, ...]) -> Ok | Refusal:
    """All five lifecycle facets must be present, each at most once."""
    if len(set(facets)) != len(facets):
        return Refusal("FACET_DUPLICATE", "a lifecycle facet repeats")
    missing = [f for f in FACETS if f not in facets]
    if missing:
        return Refusal("FACET_MISSING",
                       f"missing lifecycle facets: {missing}")
    unknown = [f for f in facets if f not in FACETS]
    if unknown:
        return Refusal("FACET_UNKNOWN", f"unknown facets: {unknown}")
    return Ok("facets complete")
