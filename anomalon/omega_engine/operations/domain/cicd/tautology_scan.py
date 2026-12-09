#!/usr/bin/env python3
"""Find checks that cannot fail.

Every gate in this repo can catch a wrong answer. None of them catches a check
that has no wrong answer to give. Four instances of that shape landed in one
crate:

  * `phi_gamma_separated` matches all four (Option, Option) combinations and
    returns `true` in every arm -- so the conjunction containing it is weaker
    than it reads, and no test can distinguish it from a constant;
  * `associativity_laws[].associative` was a hand-typed `true` that the validator
    then "checked";
  * `evidence_gate.instance_count` was a hand-typed integer compared against a
    threshold in the same file;
  * `DomainTapeSummary::authority_effect` is hard-coded `"None"` at construction
    and then asserted equal to `"None"`.

The common shape is not sloppiness. It is a category error: a verdict that is
*read* rather than *computed*. This scanner finds the mechanically detectable
members of that family in Rust sources.

  ALL_ARMS_IDENTICAL   every arm of a `match` yields the same literal
  SELF_COMPARISON      assert_eq!(x, x) and assert_ne!(x, x)
  ASSERT_LITERAL       assert!(true), assert_eq!(1, 1)

Exit 1 if any finding is not in the allowlist.

Usage:
    python -m anomalon.omega_engine.operations.infrastructure.cicd.tautology_allowlist_store [PATH ...]

AuthorityEffect: None. This reports findings; it establishes no standing.
Origin: anomalon/omega_engine/operations/domain/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:cicd:tautology_scan:v1
Scope fence: Pure Rust source scanner detecting unfalsifiable checks; creates no execution authority.
"""

from __future__ import annotations

import os
import re
from dataclasses import dataclass
from typing import Iterator, List, Optional

from anomalon.omega_engine.operations.domain.cicd.disk_binding import require_text_reader
from anomalon.omega_engine.operations.domain.cicd.ports import (
    TautologyAllowlistStorePort,
    get_tautology_allowlist_store,
)

LITERAL = re.compile(r'^(true|false|-?\d+(?:\.\d+)?|"[^"]*"|\'[^\']*\')$')
ALLOWLIST_NAME = "tautology_scan_allowlist.json"
_BRACKET_DELTA = {"{": 1, "(": 1, "[": 1, "}": -1, ")": -1, "]": -1}


@dataclass(frozen=True)
class Finding:
    kind: str
    path: str
    line: int
    detail: str

    def key(self) -> str:
        return f"{self.kind}:{self.path}:{self.detail}"


_NONCODE = re.compile(
    r'(?P<line>//[^\n]*)|(?P<block>/\*)|(?P<raw>\b(?:br|cr|r)(?P<fence>#{0,255})")'
    r'|(?P<quoted>"(?:\\[\s\S]|[^"\\])*")'
    r"|(?P<char>(?:b)?'(?:\\(?:u\{[0-9a-fA-F_]+\}|x[0-9a-fA-F]{2}|[^\n])|[^'\\\n])')"
)
_BLOCK_COMMENT_DELIMITER = re.compile(r"/\*|\*/")
_RUST_NUMBER = re.compile(
    r"-?(?:(?:0x[0-9a-fA-F_]+|0o[0-7_]+|0b[01_]+|[0-9][0-9_]*)"
    r"(?:[iu](?:8|16|32|64|128|size))?"
    r"|[0-9][0-9_]*(?:\.[0-9_]*)?(?:[eE][+-]?[0-9][0-9_]*)?(?:f32|f64)?)"
)


def _raw_literal_end(source: str, match: re.Match[str]) -> int | None:
    fence = '"' + match["fence"]
    closing = source.find(fence, match.end())
    return None if closing < 0 else closing + len(fence)


def _literal_operand(value: str) -> bool:
    while value.startswith("(") and value.endswith(")"):
        value = value[1:-1].strip()
    if value in {"true", "false"} or _RUST_NUMBER.fullmatch(value):
        return True
    if value.startswith(('b"', 'c"')):
        value = value[1:]
    token = _NONCODE.match(value)
    if token is None:
        return False
    if token["raw"] is not None:
        return _raw_literal_end(value, token) == len(value)
    return (token["quoted"] is not None or token["char"] is not None) and token.end() == len(value)


def _source_views(src: str) -> tuple[str, str]:
    """Return aligned operand text and executable punctuation, retaining source lines."""
    operands, code = [], []
    offset = 0
    while match := _NONCODE.search(src, offset):
        start, end = match.span()
        if match["raw"] is not None:
            end = _raw_literal_end(src, match) or len(src)
        elif match["block"] is not None:
            depth = 1
            for delimiter in _BLOCK_COMMENT_DELIMITER.finditer(src, end):
                depth += 1 if delimiter[0] == "/*" else -1
                if depth == 0:
                    end = delimiter.end()
                    break
            else:
                end = len(src)
        token = src[start:end]
        blank = re.sub(r"[^\n]+", lambda segment: " " * len(segment[0]), token)
        gap = src[offset:start]
        code.extend((gap, blank))
        is_comment = match["line"] is not None or match["block"] is not None
        operands.extend((gap, blank if is_comment else token))
        offset = end
    operands.append(src[offset:])
    code.append(src[offset:])
    return "".join(operands), "".join(code)


def _closing(code: str, opening: int, left: str, right: str) -> int | None:
    depth = 0
    for pos in range(opening, len(code)):
        if code[pos] == left:
            depth += 1
        elif code[pos] == right:
            depth -= 1
            if depth == 0:
                return pos
    return None


def _arm_bodies(text: str, code: str) -> list[str]:
    """Read every outer arm, including a block followed by a pattern without a comma."""
    bodies = []
    start = None
    depth = 0
    for pos, char in enumerate(code):
        if depth == 0 and code.startswith("=>", pos):
            if start is not None:
                # With no separating comma, Rust requires the preceding arm to
                # have a block expression. Finish it before reading this pattern.
                opening = start
                while opening < pos and text[opening].isspace():
                    opening += 1
                if code[opening : opening + 1] != "{":
                    return []
                close = _closing(code, opening, "{", "}")
                if close is None or close >= pos:
                    return []
                bodies.append(text[opening : close + 1])
            start = pos + 2
        elif depth == 0 and char == "," and start is not None:
            bodies.append(text[start:pos].strip())
            start = None
        else:
            depth += _BRACKET_DELTA.get(char, 0)
    if start is not None:
        bodies.append(text[start:].strip())
    # A block containing statements can have observable effects. Only a plain
    # literal, or a block around that literal, supplies a constant-arm finding.
    return [body[1:-1].strip() if body.startswith("{") and body.endswith("}") else body for body in bodies]


def _all_arms_identical(bodies: List[str]) -> bool:
    return len(bodies) >= 2 and len(set(bodies)) == 1 and LITERAL.fullmatch(bodies[0]) is not None


def _scan_identical_arms(path: str, text: str, code: str) -> Iterator[Finding]:
    for match in re.finditer(r"\bmatch\b", code):
        brace = code.find("{", match.end())
        # Comments and quoted contents are masked with whitespace to preserve
        # positions. Only executable characters consume the scrutinee budget.
        if brace < 0 or len("".join(code[match.end():brace].split())) > 200:
            continue
        close = _closing(code, brace, "{", "}")
        if close is None:
            continue
        bodies = _arm_bodies(text[brace + 1 : close], code[brace + 1 : close])
        if _all_arms_identical(bodies):
            line = code.count("\n", 0, match.start()) + 1
            yield Finding("ALL_ARMS_IDENTICAL", path, line, f"{len(bodies)} arm(s) all yield {bodies[0]}")


def _operands(text: str, code: str) -> list[str]:
    parts = []
    depth = 0
    start = 0
    for pos, char in enumerate(code):
        if char == "," and depth == 0:
            parts.append(text[start:pos].strip())
            start = pos + 1
        else:
            depth += _BRACKET_DELTA.get(char, 0)
    parts.append(text[start:].strip())
    return parts


def _scan_asserts(path: str, text: str, code: str) -> Iterator[Finding]:
    for match in re.finditer(r"\b(assert(?:_eq|_ne)?)!\s*\(", code):
        end = _closing(code, match.end() - 1, "(", ")")
        if end is None:
            continue
        parts = _operands(text[match.end():end], code[match.end():end])
        first = parts[0]
        line = code.count("\n", 0, match.start()) + 1
        if match[1] == "assert":
            if first != "false" and LITERAL.fullmatch(first):
                yield Finding("ASSERT_LITERAL", path, line, f"asserts the literal {first}")
        elif len(parts) >= 2:
            if first and first == parts[1]:
                yield Finding("SELF_COMPARISON", path, line, f"both sides are `{first}`")
            elif _literal_operand(first) and _literal_operand(parts[1]):
                yield Finding("ASSERT_LITERAL", path, line, f"asserts the literal {first}")


def scan_rust(path: str, src: str) -> Iterator[Finding]:
    if "match" not in src and "assert" not in src:
        return
    text, code = _source_views(src)
    yield from _scan_identical_arms(path, text, code)
    yield from _scan_asserts(path, text, code)


def _rust_files_under(root: str) -> List[str]:
    if os.path.isfile(root):
        return [root]
    files: List[str] = []
    for directory, _, names in os.walk(root):
        if "target" in directory.split(os.sep):
            continue
        _append_rust_names(files, directory, names)
    return files


def _append_rust_names(files: List[str], directory: str, names: List[str]) -> None:
    for name in names:
        if name.endswith(".rs"):
            files.append(os.path.join(directory, name))


def _scan_path(path: str) -> List[Finding]:
    relative = path.replace(os.sep, "/")
    try:
        return list(scan_rust(relative, require_text_reader().read_text(path)))
    except (OSError, UnicodeDecodeError):
        return []


def _collect_findings(roots: List[str]) -> List[Finding]:
    findings: List[Finding] = []
    for root in roots:
        for path in sorted(_rust_files_under(root)):
            findings.extend(_scan_path(path))
    return findings


def _baseline_document(findings: List[Finding]) -> dict:
    # key -> count. Line numbers are deliberately NOT in the key.
    keys = sorted({finding.key() for finding in findings})
    return {
        "_note": (
            "Pre-existing unfalsifiable checks, frozen so tautology_scan "
            "fails on NEW ones. Burn this list down; do not add to it "
            "without a reason. Some entries are legitimate -- an "
            "assert_eq!(f(x), f(x)) is a determinism round-trip, not a "
            "tautology -- and those should be annotated, not deleted."
        ),
        "allow": {
            key: sum(1 for finding in findings if finding.key() == key)
            for key in keys
        },
    }


def _live_findings(findings: List[Finding], allow: dict) -> List[Finding]:
    # Allow at most the baselined COUNT per key; surplus occurrences are live.
    seen: dict = {}
    live: List[Finding] = []
    for finding in sorted(findings, key=lambda item: (item.path, item.line)):
        key = finding.key()
        seen[key] = seen.get(key, 0) + 1
        if seen[key] > allow.get(key, 0):
            live.append(finding)
    return live


def _report_live(findings: List[Finding], live: List[Finding]) -> int:
    allowlisted = len(findings) - len(live)
    print(f"tautology_scan: {len(findings)} finding(s), {allowlisted} allowlisted\n")
    for finding in sorted(live, key=lambda item: (item.path, item.line)):
        print(f"  [{finding.kind}] {finding.path}:{finding.line}")
        print(f"      {finding.detail}")
    if not live:
        print("PASS: no unfalsifiable checks outside the allowlist.")
        return 0
    print(
        f"\nFAIL: {len(live)} check(s) that cannot fail.\n"
        "A verdict must be COMPUTED, not read. Either derive it, or record it in\n"
        f"{ALLOWLIST_NAME} with a reason."
    )
    return 1


def main(argv: List[str], *, store: Optional[TautologyAllowlistStorePort] = None) -> int:
    args = argv[1:]
    baseline = "--baseline" in args
    roots = [a for a in args if not a.startswith("--")] or ["omega_engine/crates"]
    ops_root = os.path.abspath(
        os.path.join(os.path.dirname(__file__), os.pardir, os.pardir)
    )
    allow_path = os.path.join(ops_root, "infrastructure", "cicd", ALLOWLIST_NAME)
    allow_store = store if store is not None else get_tautology_allowlist_store()
    allow = allow_store.read_allowlist(allow_path)
    findings = _collect_findings(roots)
    if not baseline:
        return _report_live(findings, _live_findings(findings, allow))
    # Ratchet: freeze what exists so the gate fails on anything NEW.
    allow_store.write_allowlist(allow_path, _baseline_document(findings))
    print(f"baselined {len({f.key() for f in findings})} finding(s) -> {ALLOWLIST_NAME}")
    return 0
