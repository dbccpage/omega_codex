#!/usr/bin/env python3
"""Sprint 4 stage S4.2: claim declaration and binding parser/validator (v3).

Implements the Plan v3.2 (006) section 3 contract mechanically:
  <!-- claim: CLAIM_ID sha256=<paper claim hash> -->
  <!-- bind: CLAIM_ID NODE_ID sha256=<node statement hash> rev=<node revision> role=<role> [evidence=<ref>] -->

Hardened rules enforced (PR #2042 dual-reviewer calibration pass):
- UTF-8 file I/O with explicit ``with`` context managers everywhere.
- Line endings normalized (CRLF/CR -> LF) before standalone checks and hashing.
- Fenced code blocks (backtick or tilde fences) are tracked so ``# comment``
  lines inside code blocks do not truncate claim spans and marker examples
  inside code blocks are not treated as live declarations or bindings.
- Markers must stand alone on their line; a marker sharing a line with other
  content is a diagnostic, never silently dropped from claim hashing.
- Marker candidates that fail the strict syntax are detected and reported as
  MALFORMED; any claim ID referenced by a duplicate declaration or malformed/
  non-standalone bind marker is marked BOUND_INVALID rather than projecting
  BOUND_VALIDATED or DECLARED_UNBOUND without diagnostics.
- Duplicate claim declarations in a paper and duplicate node IDs in the DAG
  are rejected with all locations reported; nothing is overwritten.
- A claim's span runs from its declaration to the next non-fenced heading or
  standalone claim declaration; the paper hash is sha256 over the
  canonicalized span (LF endings, trailing whitespace stripped, standalone
  marker lines excluded).
- Node integrity is verified, not trusted: each bound node's statement is
  re-digested and compared with its stored statement_sha256 before its pin is
  read.
- Evidence availability resolves local paths relative to ``repo_root`` (with
  path-traversal protection): RECORDED only if the file exists under
  ``repo_root``, MISSING if referenced but absent/outside root, UNVERIFIED if
  omitted.
- Modes: inventory (default) reports without failing on undeclared or unbound
  claims; --strict (the S4.3 pilot gate) additionally rejects empty
  inventories, unbound claims, and bindings without RECORDED evidence.

Hash equality establishes content stability, never mathematical equivalence.
A validated binding is an asserted binding.

Usage:
  sprint4_binding_parser.py [--strict] <repo_root> <paper.md> [more...]
  sprint4_binding_parser.py --self-test
Deterministic, stdlib only, read-only.
"""

from __future__ import annotations

import glob
import hashlib
import json
import os
import re
import sys

ROLES = {
    "direct",
    "premise",
    "composition",
    "specialization",
    "example",
    "counterexample",
    "context",
}
CLAIM_RE = re.compile(r"^<!--\s*claim:\s*([A-Za-z0-9\-]+)\s+sha256=([0-9a-f]{64})\s*-->$")
BIND_RE = re.compile(
    r"^<!--\s*bind:\s*([A-Za-z0-9\-]+)\s+([A-Za-z]+-[0-9]+)\s+"
    r"sha256=([0-9a-f]{64})\s+rev=([0-9]+)\s+role=([a-z]+)(?:\s+evidence=(\S+))?\s*-->$"
)
CLAIM_RE_EMBED = re.compile(r"<!--\s*claim:\s*([A-Za-z0-9\-]+)\s+sha256=([0-9a-f]{64})\s*-->")
BIND_RE_EMBED = re.compile(
    r"<!--\s*bind:\s*([A-Za-z0-9\-]+)\s+([A-Za-z]+-[0-9]+)\s+"
    r"sha256=([0-9a-f]{64})\s+rev=([0-9]+)\s+role=([a-z]+)(?:\s+evidence=(\S+))?\s*-->"
)
CLAIM_CAND = re.compile(r"<!--\s*claim:")
BIND_CAND = re.compile(r"<!--\s*bind:")
CLAIM_ID_HINT = re.compile(r"<!--\s*(?:claim|bind):\s*([A-Za-z0-9\-]+)")
HEADING_RE = re.compile(r"^#{1,6}\s")
FENCE_RE = re.compile(r"^\s{0,3}(`{3,}|~{3,})")


class DuplicateNodeError(Exception):
    pass


def statement_digest(statement: str) -> str:
    return hashlib.sha256(statement.encode("utf-8")).hexdigest()


def _update_fence_state(line: str, active_fence: tuple[str, int] | None) -> tuple[str, int] | None:
    """Update Markdown fenced code block state for a single LF-normalized line."""
    m = FENCE_RE.match(line)
    if not m:
        return active_fence
    marker = m.group(1)
    ch, length = marker[0], len(marker)
    if active_fence is None:
        return (ch, length)
    if active_fence[0] == ch and length >= active_fence[1] and line.strip() == ch * len(line.strip()):
        return None
    return active_fence


def _is_standalone_marker(line: str) -> bool:
    s = line.strip()
    return s == line and bool(CLAIM_RE.match(s) or BIND_RE.match(s))


def _resolve_evidence_availability(evidence_ref: str | None, repo_root: str | None) -> str:
    """Resolve evidence availability relative to repo_root without trusting arbitrary strings."""
    if not evidence_ref:
        return "UNVERIFIED"
    if repo_root is None:
        return "UNVERIFIED"
    root_real = os.path.realpath(repo_root)
    candidate_real = os.path.realpath(os.path.join(root_real, evidence_ref))
    try:
        inside_root = os.path.commonpath([root_real, candidate_real]) == root_real
    except ValueError:
        inside_root = False
    if not inside_root or not os.path.isfile(candidate_real):
        return "MISSING"
    return "RECORDED"


def load_nodes(root: str) -> dict[str, dict]:
    nodes: dict[str, dict] = {}
    locations: dict[str, str] = {}
    for p in sorted(glob.glob(os.path.join(root, "dag/v2/nodes/*/*.json"))):
        with open(p, encoding="utf-8") as fh:
            d = json.load(fh)
        if d["id"] in nodes:
            raise DuplicateNodeError(f"duplicate node id {d['id']}: {locations[d['id']]} and {p}")
        nodes[d["id"]] = d
        locations[d["id"]] = p
    return nodes


def canonical_span(lines: list[str]) -> str:
    """Hash a span after stripping trailing whitespace and excluding standalone marker lines."""
    kept = []
    active_fence: tuple[str, int] | None = None
    for ln in lines:
        norm = ln.rstrip("\r")
        if active_fence is None and _is_standalone_marker(norm):
            continue
        active_fence = _update_fence_state(norm, active_fence)
        kept.append(norm.rstrip())
    return hashlib.sha256("\n".join(kept).encode("utf-8")).hexdigest()


def _fence_mask(lines: list[str]) -> list[bool]:
    """Return True for lines that are fence delimiters or inside fenced code blocks."""
    masked: list[bool] = []
    active_fence: tuple[str, int] | None = None
    for ln in lines:
        next_fence = _update_fence_state(ln, active_fence)
        masked.append(active_fence is not None or next_fence is not None)
        active_fence = next_fence
    return masked


def parse_paper(path: str, nodes: dict[str, dict], repo_root: str | None = None) -> dict:
    with open(path, encoding="utf-8", newline="") as fh:
        raw = fh.read()
    lines = raw.replace("\r\n", "\n").replace("\r", "\n").split("\n")
    in_fence = _fence_mask(lines)

    diagnostics: list[dict] = []
    decls: dict[str, tuple[str, int]] = {}  # cid -> (declared_hash, line_index)
    binds: list[dict] = []
    claim_diagnostic_reasons: dict[str, list[str]] = {}

    for i, ln in enumerate(lines):
        if in_fence[i]:
            continue
        is_claim, is_bind = CLAIM_CAND.search(ln), BIND_CAND.search(ln)
        if not (is_claim or is_bind):
            continue
        s = ln.strip()
        embedded = CLAIM_RE_EMBED.search(ln) or BIND_RE_EMBED.search(ln)
        if s != ln or not (CLAIM_RE.match(s) or BIND_RE.match(s)):
            kind = "MARKER_NOT_STANDALONE" if embedded else "MALFORMED_MARKER"
            diagnostics.append({"line": i + 1, "kind": kind, "text": ln[:100]})
            hint = CLAIM_ID_HINT.search(ln)
            if hint:
                claim_diagnostic_reasons.setdefault(hint.group(1), []).append(
                    f"line {i + 1}: {kind.lower()} references claim {hint.group(1)}"
                )
            continue
        m = CLAIM_RE.match(s)
        if m:
            cid = m.group(1)
            if cid in decls:
                diagnostics.append(
                    {
                        "line": i + 1,
                        "kind": "DUPLICATE_DECLARATION",
                        "claim": cid,
                        "first_line": decls[cid][1] + 1,
                    }
                )
                claim_diagnostic_reasons.setdefault(cid, []).append(
                    f"line {i + 1}: duplicate declaration (first at line {decls[cid][1] + 1})"
                )
            else:
                decls[cid] = (m.group(2), i)
            continue
        b = BIND_RE.match(s)
        if b:
            binds.append(
                {
                    "claim": b.group(1),
                    "node": b.group(2),
                    "sha256": b.group(3),
                    "rev": int(b.group(4)),
                    "role": b.group(5),
                    "evidence": b.group(6),
                    "line": i + 1,
                }
            )

    claims: dict[str, dict] = {}
    items = sorted(decls.items(), key=lambda kv: kv[1][1])
    for cid, (dhash, li) in items:
        end = len(lines)
        for j in range(li + 1, len(lines)):
            if in_fence[j]:
                continue
            if HEADING_RE.match(lines[j]) or bool(CLAIM_RE.match(lines[j])):
                end = j
                break
        actual = canonical_span(lines[li + 1 : end])
        claims[cid] = {
            "declared_hash": dhash,
            "span_hash": actual,
            "paper_hash_valid": actual == dhash,
            "bindings": [],
            "condition": None,
            "invalid_reasons": [],
        }

    orphan_binds: list[dict] = []
    for b in binds:
        if b["claim"] in claims:
            claims[b["claim"]]["bindings"].append(b)
        else:
            orphan_binds.append(b)

    for cid, c in claims.items():
        reasons = list(claim_diagnostic_reasons.get(cid, ()))
        if not c["paper_hash_valid"]:
            reasons.append("paper claim hash mismatch (span edited since declaration)")
        for b in c["bindings"]:
            avail = _resolve_evidence_availability(b["evidence"], repo_root)
            b["evidence_availability"] = avail
            if avail == "MISSING":
                reasons.append(
                    f"line {b['line']}: evidence path '{b['evidence']}' not found under repo_root"
                )
            if b["role"] not in ROLES:
                reasons.append(f"line {b['line']}: role '{b['role']}' not in vocabulary")
            node = nodes.get(b["node"])
            if node is None:
                reasons.append(f"line {b['line']}: node {b['node']} not in DAG")
                continue
            if statement_digest(node.get("statement", "")) != node.get("statement_sha256"):
                reasons.append(
                    f"line {b['line']}: node {b['node']} record is stale - "
                    "its statement does not digest to its stored statement_sha256"
                )
                continue
            if node.get("statement_sha256") != b["sha256"]:
                reasons.append(f"line {b['line']}: node statement hash mismatch for {b['node']}")
            if int(node.get("revision", -1)) != b["rev"]:
                reasons.append(
                    f"line {b['line']}: node revision mismatch for {b['node']} "
                    f"(bound rev={b['rev']}, current rev={node.get('revision')})"
                )
        c["invalid_reasons"] = reasons
        if reasons:
            c["condition"] = "BOUND_INVALID"
        elif not c["bindings"]:
            c["condition"] = "DECLARED_UNBOUND"
        else:
            c["condition"] = "BOUND_VALIDATED"

    return {
        "paper": path,
        "declarations": len(decls),
        "inventory": "ESTABLISHED" if decls else "INVENTORY_NOT_ESTABLISHED",
        "claims": claims,
        "orphan_bindings": orphan_binds,
        "diagnostics": diagnostics,
    }


def build_fixture(tmp: str) -> tuple[str, str, str, str]:
    os.makedirs(os.path.join(tmp, "dag/v2/nodes/ab"))
    os.makedirs(os.path.join(tmp, "receipts"))
    with open(os.path.join(tmp, "receipts/c-ok.json"), "w", encoding="utf-8") as fh:
        fh.write('{"status":"PASS"}\n')

    stmt = "x > 0"
    node = {
        "id": "DER-1",
        "statement": stmt,
        "statement_sha256": statement_digest(stmt),
        "revision": 3,
    }
    with open(os.path.join(tmp, "dag/v2/nodes/ab/n.json"), "w", encoding="utf-8") as fh:
        json.dump(node, fh)

    stale = {
        "id": "DER-2",
        "statement": "y < 0",
        "statement_sha256": statement_digest("y > 0"),
        "revision": 1,
    }
    with open(os.path.join(tmp, "dag/v2/nodes/ab/n2.json"), "w", encoding="utf-8") as fh:
        json.dump(stale, fh)

    # Non-ASCII UTF-8 node to guard against locale-dependent decoding failures
    uni_stmt = "∀ x ∈ ℝ, q₁₂(A) ≥ 0"
    uni_node = {
        "id": "DER-3",
        "statement": uni_stmt,
        "statement_sha256": statement_digest(uni_stmt),
        "revision": 1,
    }
    with open(os.path.join(tmp, "dag/v2/nodes/ab/n3.json"), "w", encoding="utf-8") as fh:
        json.dump(uni_node, fh, ensure_ascii=False)

    fenced_body = [
        "```python",
        "# not a markdown heading",
        "<!-- claim: FAKE-INSIDE-FENCE sha256=" + ("f" * 64) + " -->",
        "x = 1",
        "```",
        "After the fence.",
        "",
    ]
    h_ok = canonical_span(["The value is positive.", "", ""])
    h_unbound = canonical_span(["Nothing bound here.", ""])
    h_fence = canonical_span(fenced_body)
    lines = [
        "# Fixture paper",
        "",
        f"<!-- claim: C-OK sha256={h_ok} -->",
        "The value is positive.",
        "",
        f"<!-- bind: C-OK DER-1 sha256={statement_digest(stmt)} rev=3 role=direct evidence=receipts/c-ok.json -->",
        "",
        "## Next section",
        "",
        f"<!-- claim: C-UNBOUND sha256={h_unbound} -->",
        "Nothing bound here.",
        "",
        f"<!-- claim: C-FENCE sha256={h_fence} -->",
        *fenced_body,
        f'<!-- claim: C-PAPEREDIT sha256={"0" * 64} -->',
        "Edited after declaration.",
        "",
        f'<!-- claim: C-NODEEDIT sha256={canonical_span(["Points at a changed node.", ""])} -->',
        "Points at a changed node.",
        "",
        f'<!-- bind: C-NODEEDIT DER-1 sha256={"b" * 64} rev=3 role=premise -->',
        f'<!-- claim: C-STALE sha256={canonical_span(["Bound to a stale node record.", ""])} -->',
        "Bound to a stale node record.",
        "",
        f'<!-- bind: C-STALE DER-2 sha256={statement_digest("y > 0")} rev=1 role=direct -->',
        f'<!-- claim: C-REV sha256={canonical_span(["Bound at the wrong revision.", ""])} -->',
        "Bound at the wrong revision.",
        "",
        f"<!-- bind: C-REV DER-1 sha256={statement_digest(stmt)} rev=2 role=direct -->",
        f'<!-- claim: C-ROLE sha256={canonical_span(["Bound with a bad role.", ""])} -->',
        "Bound with a bad role.",
        "",
        f"<!-- bind: C-ROLE DER-1 sha256={statement_digest(stmt)} rev=3 role=sideways -->",
        f'<!-- claim: C-MISSING sha256={canonical_span(["Bound to a missing node.", ""])} -->',
        "Bound to a missing node.",
        "",
        f"<!-- bind: C-MISSING DER-999 sha256={statement_digest(stmt)} rev=1 role=direct -->",
        f'<!-- claim: C-BAD-EV sha256={canonical_span(["Bound with a nonexistent evidence path.", ""])} -->',
        "Bound with a nonexistent evidence path.",
        "",
        f"<!-- bind: C-BAD-EV DER-1 sha256={statement_digest(stmt)} rev=3 role=direct evidence=receipts/missing.json -->",
        f'<!-- claim: C-DUP sha256={canonical_span(["First declaration.", ""])} -->',
        "First declaration.",
        "",
        f'<!-- claim: C-DUP sha256={canonical_span(["Second declaration."])} -->',
        "Second declaration.",
        "",
        "<!-- claim: C-MALFORMED sha256=invalid -->",
        "Text after a malformed declaration.",
        "",
        f'<!-- claim: C-MIXED sha256={canonical_span(["A valid claim with one good and one malformed bind.", ""])} -->',
        "A valid claim with one good and one malformed bind.",
        "",
        f"<!-- bind: C-MIXED DER-1 sha256={statement_digest(stmt)} rev=3 role=direct -->",
        "<!-- bind: C-MIXED DER-1 sha256=invalid rev=3 role=direct -->",
        f"Inline math shares a line. <!-- bind: C-OK DER-1 sha256={statement_digest(stmt)} rev=3 role=context -->",
        f"<!-- bind: C-GHOST DER-1 sha256={statement_digest(stmt)} rev=3 role=direct -->",
    ]
    p = os.path.join(tmp, "paper.md")
    with open(p, "w", encoding="utf-8", newline="") as fh:
        fh.write("\n".join(lines))

    crlf_paper = os.path.join(tmp, "paper_crlf.md")
    crlf_lines = [
        "# CRLF paper",
        "",
        f"<!-- claim: C-CRLF sha256={canonical_span(['Valid claim with CRLF endings.', '', ''])} -->",
        "Valid claim with CRLF endings.",
        "",
        f"<!-- bind: C-CRLF DER-1 sha256={statement_digest(stmt)} rev=3 role=direct evidence=receipts/c-ok.json -->",
    ]
    with open(crlf_paper, "w", encoding="utf-8", newline="") as fh:
        fh.write("\r\n".join(crlf_lines) + "\r\n")

    empty = os.path.join(tmp, "empty.md")
    with open(empty, "w", encoding="utf-8", newline="") as fh:
        fh.write("# No claims here.\n\nJust prose.\n")
    return p, crlf_paper, empty, tmp


def self_test() -> int:
    import tempfile

    root = tempfile.mkdtemp()
    paper, crlf_paper, empty, repo_root = build_fixture(root)
    nodes = load_nodes(root)
    r = parse_paper(paper, nodes, repo_root=repo_root)
    r_crlf = parse_paper(crlf_paper, nodes, repo_root=repo_root)

    got = {cid: c["condition"] for cid, c in r["claims"].items()}
    expect = {
        # C-OK also has an inline non-standalone bind diagnostic targeting C-OK -> BOUND_INVALID
        "C-OK": "BOUND_INVALID",
        "C-UNBOUND": "DECLARED_UNBOUND",
        "C-FENCE": "DECLARED_UNBOUND",
        "C-PAPEREDIT": "BOUND_INVALID",
        "C-NODEEDIT": "BOUND_INVALID",
        "C-STALE": "BOUND_INVALID",
        "C-REV": "BOUND_INVALID",
        "C-ROLE": "BOUND_INVALID",
        "C-MISSING": "BOUND_INVALID",
        "C-BAD-EV": "BOUND_INVALID",
        "C-MIXED": "BOUND_INVALID",
        "C-DUP": "BOUND_INVALID",
    }
    kinds = {d["kind"] for d in r["diagnostics"]}
    checks = {
        "conditions": got == expect,
        "duplicate_diagnostic": "DUPLICATE_DECLARATION" in kinds,
        "malformed_diagnostics": "MALFORMED_MARKER" in kinds,
        "not_standalone_diagnostic": "MARKER_NOT_STANDALONE" in kinds,
        "orphan_binding": len(r["orphan_bindings"]) == 1,
        "mixed_claim_marked_invalid_with_diagnostic": got.get("C-MIXED") == "BOUND_INVALID"
        and "MALFORMED_MARKER" in kinds,
        "duplicate_claim_marked_invalid": got.get("C-DUP") == "BOUND_INVALID",
        "empty_inventory": parse_paper(empty, nodes, repo_root=repo_root)["inventory"]
        == "INVENTORY_NOT_ESTABLISHED",
        "evidence_recorded_when_exists": r["claims"]["C-OK"]["bindings"][0]["evidence_availability"]
        == "RECORDED",
        "evidence_missing_when_absent": r["claims"]["C-BAD-EV"]["bindings"][0][
            "evidence_availability"
        ]
        == "MISSING",
        "fenced_code_block_comment_and_marker_ignored": "FAKE-INSIDE-FENCE" not in r["claims"]
        and r["claims"]["C-FENCE"]["paper_hash_valid"],
        "crlf_normalized_cleanly": r_crlf["diagnostics"] == []
        and r_crlf["claims"]["C-CRLF"]["condition"] == "BOUND_VALIDATED",
        "utf8_node_loaded": "DER-3" in nodes,
    }
    # duplicate node id rejection
    os.makedirs(os.path.join(root, "dag/v2/nodes/cd"), exist_ok=True)
    with open(os.path.join(root, "dag/v2/nodes/cd/dup.json"), "w", encoding="utf-8") as fh:
        json.dump(
            {
                "id": "DER-1",
                "statement": "z",
                "statement_sha256": statement_digest("z"),
                "revision": 1,
            },
            fh,
        )
    try:
        load_nodes(root)
        checks["duplicate_node_rejected"] = False
    except DuplicateNodeError:
        checks["duplicate_node_rejected"] = True

    for k, v in checks.items():
        print(f"  {k}: {'PASS' if v else 'FAIL'}")
    ok = all(checks.values())
    print("SELF-TEST", "PASS" if ok else "FAIL")
    return 0 if ok else 1


def main(argv: list[str]) -> int:
    if "--self-test" in argv:
        return self_test()
    strict = "--strict" in argv
    args = [a for a in argv[1:] if not a.startswith("--")]
    if len(args) < 2:
        print(
            "usage: sprint4_binding_parser.py [--strict] <repo_root> <paper.md> [more...]",
            file=sys.stderr,
        )
        return 2
    root, papers = args[0], args[1:]
    try:
        nodes = load_nodes(root)
    except DuplicateNodeError as ex:
        print(f"DUPLICATE NODE: {ex}", file=sys.stderr)
        return 1
    reports = [parse_paper(p, nodes, repo_root=root) for p in papers]
    print(json.dumps(reports, indent=1, sort_keys=True))
    fail = False
    for r in reports:
        if r["diagnostics"] or r["orphan_bindings"]:
            fail = True
        for c in r["claims"].values():
            if c["condition"] == "BOUND_INVALID":
                fail = True
            if strict and c["condition"] == "DECLARED_UNBOUND":
                fail = True
            if strict and any(b.get("evidence_availability") != "RECORDED" for b in c["bindings"]):
                fail = True
        if strict and r["inventory"] != "ESTABLISHED":
            fail = True
    return 1 if fail else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
