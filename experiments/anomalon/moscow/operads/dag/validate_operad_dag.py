#!/usr/bin/env python3
"""Fail-closed validator for the canonical Moscow Operads derivation DAG.

AuthorityEffect: None.
GenesisEffect: None.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import sys
from collections import deque
from dataclasses import dataclass
from typing import Any

import jsonschema

REPO_ROOT = pathlib.Path(__file__).resolve().parents[5]
DAG_DIR = pathlib.Path(__file__).resolve().parent
DEFAULT_DAG_PATH = DAG_DIR / "derivation_dag.json"
SCHEMA_PATH = REPO_ROOT / "dag" / "v2" / "schemas" / "dag_v2.schema.json"
CLAIM_LEDGER_PATH = (
    REPO_ROOT
    / "atlas"
    / "papers"
    / "008_proposal_fidelity_protocol"
    / "operads"
    / "paper_claim_ledger.md"
)

ALLOWED_BUCKETS = ("DERIVED", "OWED", "IMAGINED")
ALLOWED_EDGE_KINDS = ("derives", "supplies_terms", "motivates_bridge", "extends_to")
FORBIDDEN_AXIOMS = frozenset({"Classical.choice", "sorryAx"})
REQUIRED_DECISION_IDS = (
    "OP-DEC-01",
    "OP-DEC-02",
    "OP-DEC-03",
    "OP-DEC-04",
    "OP-DEC-05",
    "OP-DEC-06",
    "WOL-DEC-01",
)

# Constructed dynamically so validator source itself holds no literal matches.
_RETIRED_TERM = "admis" + "sion"
_FORBIDDEN_PHRASES = (
    "pro" + "ves",
    "pro" + "ve",
    "pro" + "ved",
    "pro" + "ving",
    "guaran" + "tees",
    "mathematically " + "verifies",
    "fundament" + "ally",
    "true " + "intelligence",
    "impos" + "sible",
    "uni" + "versal",
    "flaw" + "less",
    "per" + "fectly",
    "clear" + "ly",
    "obvi" + "ously",
    "sim" + "ply",
    "mere" + "ly",
    "weapon" + "ized",
    "meta" + "physics",
    "onto" + "logy",
    "philo" + "sophy",
    "philo" + "sophical",
    "presup" + "position",
    "known " + "condition",
    "first " + "principles",
    "transcen" + "dental",
)
_FORBIDDEN_PATTERNS = tuple(
    (phrase, re.compile(r"\b" + re.escape(phrase) + r"\b", re.IGNORECASE))
    for phrase in _FORBIDDEN_PHRASES
)
_CLAIM_ROW_RE = re.compile(r"^\|\s*`([A-Za-z0-9-]+)`\s*\|", re.MULTILINE)
_CARGO_PKG_RE = re.compile(r'^\s*name\s*=\s*"([^"]+)"', re.MULTILINE)


class DagValidationError(ValueError):
    """Raised when the operad derivation DAG violates any structural or semantic gate."""


@dataclass(frozen=True)
class ValidationSummary:
    valid: bool
    schema_version: str
    total_nodes: int
    bucket_counts: dict[str, int]
    total_edges: int
    edge_kind_counts: dict[str, int]
    lean_modules_verified: int
    lean_theorems_bound: int
    rust_checks_bound: int
    claims_covered: int
    decisions_covered: int


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def _check_claim_hygiene(text: str, context: str) -> None:
    lower = text.lower()
    if _RETIRED_TERM in lower:
        raise DagValidationError(f"Retired term found in {context}: {text!r}")
    for phrase, pattern in _FORBIDDEN_PATTERNS:
        if pattern.search(text):
            raise DagValidationError(f"Forbidden Claim Hygiene term {phrase!r} in {context}: {text!r}")


def _unique_nonblank_strings(items: Any, context: str) -> list[str]:
    if not isinstance(items, list):
        raise DagValidationError(f"{context} must be a list of strings")
    seen: set[str] = set()
    out: list[str] = []
    for item in items:
        if not isinstance(item, str) or not item.strip():
            raise DagValidationError(f"{context} contains blank or non-string entry: {item!r}")
        if item in seen:
            raise DagValidationError(f"{context} contains duplicate entry {item!r}")
        seen.add(item)
        out.append(item)
    return out


def _collect_cargo_packages(repo_root: pathlib.Path) -> dict[str, list[pathlib.Path]]:
    packages: dict[str, list[pathlib.Path]] = {}
    search_roots = [
        repo_root / "code" / "rust",
        repo_root / "experiments" / "pfp" / "operads" / "code" / "rust",
    ]
    for root in search_roots:
        if not root.exists():
            continue
        for cargo_toml in root.rglob("Cargo.toml"):
            if "anomalon" in cargo_toml.parts and "moscow" not in cargo_toml.parts:
                continue
            text = cargo_toml.read_text(encoding="utf-8", errors="replace")
            match = _CARGO_PKG_RE.search(text)
            if match:
                packages.setdefault(match.group(1), []).append(cargo_toml)
    return packages


def _lean_decl_exists(lean_text: str, symbol: str) -> bool:
    leaf = symbol.split(".")[-1]
    decl_pat = re.compile(
        rf"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma|def|abbrev|inductive|structure)\s+"
        rf"(?:[A-Za-z0-9_.]*\.)?{re.escape(leaf)}\b",
        re.MULTILINE,
    )
    if decl_pat.search(lean_text):
        return True
    audit_pat = re.compile(rf"#print\s+axioms\s+[A-Za-z0-9_.]*{re.escape(leaf)}\b")
    return bool(audit_pat.search(lean_text))


def _load_ledger_claim_ids(ledger_path: pathlib.Path) -> list[str]:
    if not ledger_path.is_file():
        raise DagValidationError(f"Missing canonical claim ledger: {ledger_path}")
    text = ledger_path.read_text(encoding="utf-8")
    ids = _CLAIM_ROW_RE.findall(text)
    if not ids:
        raise DagValidationError(f"No claim IDs parsed from {ledger_path}")
    return ids


def validate_dag_data(
    data: dict[str, Any],
    repo_root: pathlib.Path = REPO_ROOT,
    schema_path: pathlib.Path = SCHEMA_PATH,
    ledger_path: pathlib.Path = CLAIM_LEDGER_PATH,
) -> ValidationSummary:
    if not isinstance(data, dict):
        raise DagValidationError("DAG root must be a JSON object")

    required_top = (
        "schema_version",
        "title",
        "description",
        "authority_effect",
        "authorized_by",
        "claim_hygiene_scope",
        "buckets",
        "terms_catalog",
        "lean_inventory",
        "counts",
        "nodes",
        "edges",
    )
    missing_top = [k for k in required_top if k not in data]
    if missing_top:
        raise DagValidationError(f"Missing top-level keys: {missing_top}")

    if data["schema_version"] != "2.0.0":
        raise DagValidationError(f"schema_version must be '2.0.0', got {data['schema_version']!r}")
    if data["authority_effect"] != "None":
        raise DagValidationError(f"authority_effect must be 'None', got {data['authority_effect']!r}")
    if data["authorized_by"] is not None:
        raise DagValidationError(f"authorized_by must be null, got {data['authorized_by']!r}")

    _check_claim_hygiene(str(data["title"]), "title")
    _check_claim_hygiene(str(data["description"]), "description")

    scope = data["claim_hygiene_scope"]
    if not isinstance(scope, dict):
        raise DagValidationError("claim_hygiene_scope must be an object")
    for key in ("supports", "does_not_support", "narrowest_defensible_claim", "next_test_needed"):
        val = scope.get(key)
        if not isinstance(val, str) or not val.strip():
            raise DagValidationError(f"claim_hygiene_scope.{key} must be a non-empty string")
        _check_claim_hygiene(val, f"claim_hygiene_scope.{key}")

    schema = json.loads(schema_path.read_text(encoding="utf-8"))
    resolver = jsonschema.Draft202012Validator(schema)
    node_validator = jsonschema.Draft202012Validator(
        {"$defs": schema["$defs"], "$ref": "#/$defs/DagNodeV2"},
        format_checker=resolver.format_checker,
    )
    edge_validator = jsonschema.Draft202012Validator(
        {"$defs": schema["$defs"], "$ref": "#/$defs/EdgeTransitionV2"},
        format_checker=resolver.format_checker,
    )

    buckets_decl = data["buckets"]
    if not isinstance(buckets_decl, dict) or set(buckets_decl.keys()) != set(ALLOWED_BUCKETS):
        raise DagValidationError(f"buckets keys must be {ALLOWED_BUCKETS}, got {list(buckets_decl.keys())}")
    for bname, bobj in buckets_decl.items():
        if not isinstance(bobj, dict) or not isinstance(bobj.get("definition"), str):
            raise DagValidationError(f"buckets.{bname} must define a string definition")
        _check_claim_hygiene(bobj["definition"], f"buckets.{bname}.definition")

    terms_catalog = data["terms_catalog"]
    if not isinstance(terms_catalog, dict) or not terms_catalog:
        raise DagValidationError("terms_catalog must be a non-empty object")

    lean_inventory = data["lean_inventory"]
    if not isinstance(lean_inventory, list) or not lean_inventory:
        raise DagValidationError("lean_inventory must be a non-empty list")
    seen_inv_modules: set[str] = set()
    lean_text_cache: dict[str, str] = {}
    for entry in lean_inventory:
        if not isinstance(entry, dict):
            raise DagValidationError("lean_inventory entry must be an object")
        mod = entry.get("module")
        src_rel = entry.get("source")
        src_sha = entry.get("source_sha256")
        if not isinstance(mod, str) or not mod or mod in seen_inv_modules:
            raise DagValidationError(f"Duplicate or invalid lean_inventory module: {mod!r}")
        seen_inv_modules.add(mod)
        if not isinstance(src_rel, str) or not src_rel:
            raise DagValidationError(f"Missing source path for lean_inventory module {mod}")
        src_path = repo_root / src_rel
        if not src_path.is_file():
            raise DagValidationError(f"Missing Lean source on disk for {mod}: {src_rel}")
        actual_sha = _sha256_file(src_path)
        if src_sha != actual_sha:
            raise DagValidationError(f"lean_inventory source_sha256 mismatch for {src_rel}")
        lean_text_cache[src_rel] = src_path.read_text(encoding="utf-8")

    nodes = data["nodes"]
    edges = data["edges"]
    if not isinstance(nodes, list) or not nodes:
        raise DagValidationError("nodes must be a non-empty list")
    if not isinstance(edges, list) or not edges:
        raise DagValidationError("edges must be a non-empty list")

    cargo_packages = _collect_cargo_packages(repo_root)
    file_text_cache: dict[str, str] = dict(lean_text_cache)
    file_sha_cache: dict[str, str] = {}

    def get_file_text(rel: str) -> str:
        if rel not in file_text_cache:
            target = repo_root / rel
            if not target.is_file():
                raise DagValidationError(f"Missing referenced file on disk: {rel}")
            file_text_cache[rel] = target.read_text(encoding="utf-8", errors="replace")
        return file_text_cache[rel]

    def get_file_sha(rel: str) -> str:
        if rel not in file_sha_cache:
            target = repo_root / rel
            if not target.is_file():
                raise DagValidationError(f"Missing referenced file on disk: {rel}")
            file_sha_cache[rel] = _sha256_file(target)
        return file_sha_cache[rel]

    node_by_id: dict[str, dict[str, Any]] = {}
    node_order: list[str] = []
    seen_codes: set[str] = set()
    bucket_counts = {b: 0 for b in ALLOWED_BUCKETS}
    defined_terms_map: dict[str, list[str]] = {}
    lean_theorems_bound = 0
    rust_checks_bound = 0
    covered_refs: set[str] = set()

    for idx, node in enumerate(nodes):
        if not isinstance(node, dict):
            raise DagValidationError(f"Node #{idx} must be an object")
        errors = sorted(node_validator.iter_errors(node), key=lambda e: list(e.path))
        if errors:
            first = errors[0]
            raise DagValidationError(
                f"Node #{idx} ({node.get('id', '?')}) failed dag_v2 DagNodeV2 schema: {first.message}"
            )
        nid = node["id"]
        if nid in node_by_id:
            raise DagValidationError(f"Duplicate node id: {nid}")
        code = node["code"]
        if code in seen_codes:
            raise DagValidationError(f"Duplicate node code: {code}")
        seen_codes.add(code)

        bucket = node["bucket"]
        bucket_counts[bucket] += 1

        _check_claim_hygiene(node["title"], f"node[{nid}].title")
        _check_claim_hygiene(node["statement"], f"node[{nid}].statement")
        _check_claim_hygiene(code, f"node[{nid}].code")
        if _sha256_text(node["statement"]) != node["statement_sha256"]:
            raise DagValidationError(f"Node {nid} statement_sha256 mismatch")

        holds_on = _unique_nonblank_strings(node["holds_on"], f"node[{nid}].holds_on")
        if not holds_on:
            raise DagValidationError(f"Node {nid} holds_on must be non-empty")
        defines_terms = _unique_nonblank_strings(node["defines_terms"], f"node[{nid}].defines_terms")
        if bucket == "DERIVED" and defines_terms:
            raise DagValidationError(f"Only OWED or IMAGINED nodes may declare defines_terms (found on {nid})")
        defined_terms_map[nid] = defines_terms

        for ref in node.get("research_map_refs", []):
            covered_refs.add(ref)

        has_lean = False
        has_rust = False
        for art in node["artifacts"]:
            kind = art["kind"]
            if kind == "local_disk":
                rel = art["path"]
                text = get_file_text(rel)
                if "content_sha256" in art and art["content_sha256"] != get_file_sha(rel):
                    raise DagValidationError(f"Node {nid} local_disk content_sha256 mismatch for {rel}")
                if "symbol" in art and art["symbol"] not in text:
                    raise DagValidationError(f"Node {nid} symbol {art['symbol']!r} not found in {rel}")
            elif kind == "lean_decl":
                has_lean = True
                rel = art["file"]
                text = get_file_text(rel)
                if "source_sha256" in art and art["source_sha256"] != get_file_sha(rel):
                    raise DagValidationError(f"Node {nid} lean_decl source_sha256 mismatch for {rel}")
                allowed_axioms = set(art.get("allowed_axioms", []))
                bad_axioms = sorted(allowed_axioms & FORBIDDEN_AXIOMS)
                if bad_axioms:
                    raise DagValidationError(f"Node {nid} lean_decl allows forbidden axioms: {bad_axioms}")
                theorems = art["theorems"]
                if not theorems:
                    raise DagValidationError(f"Node {nid} lean_decl must list non-empty theorems")
                for thm in theorems:
                    if not _lean_decl_exists(text, thm):
                        raise DagValidationError(f"Node {nid} theorem/decl {thm!r} not found in {rel}")
                    lean_theorems_bound += 1
            elif kind == "rust_check":
                has_rust = True
                crate = art["crate"]
                if crate not in cargo_packages:
                    raise DagValidationError(f"Node {nid} rust_check references unknown crate {crate!r}")
                if "file" in art:
                    rel = art["file"]
                    text = get_file_text(rel)
                    if "bound_sha256" in art and art["bound_sha256"] != get_file_sha(rel):
                        raise DagValidationError(f"Node {nid} rust_check bound_sha256 mismatch for {rel}")
                    if "test_name" in art:
                        tname = art["test_name"]
                        if not re.search(rf"\bfn\s+{re.escape(tname)}\b", text):
                            raise DagValidationError(f"Node {nid} rust_check test_name {tname!r} not found in {rel}")
                rust_checks_bound += 1

        if bucket == "DERIVED":
            if not (has_lean or has_rust):
                raise DagValidationError(f"DERIVED node {nid} must bind at least one lean_decl or rust_check")
            if "S0_lean_core_host" not in holds_on:
                raise DagValidationError(f"DERIVED node {nid} must include 'S0_lean_core_host' in holds_on")

        node_by_id[nid] = node
        node_order.append(nid)

    for bname in ALLOWED_BUCKETS:
        declared = buckets_decl[bname].get("count")
        if declared != bucket_counts[bname]:
            raise DagValidationError(f"Bucket {bname} count mismatch: declared={declared}, actual={bucket_counts[bname]}")

    # Verify terms_catalog <-> defines_terms bijection
    for term_id, provider_id in terms_catalog.items():
        if not isinstance(term_id, str) or not term_id.strip():
            raise DagValidationError(f"Invalid term id in terms_catalog: {term_id!r}")
        if provider_id not in node_by_id:
            raise DagValidationError(f"Term {term_id!r} points to unknown node {provider_id!r}")
        if node_by_id[provider_id]["bucket"] not in ("OWED", "IMAGINED"):
            raise DagValidationError(f"Term {term_id!r} provider {provider_id} must be OWED or IMAGINED")
        if term_id not in defined_terms_map[provider_id]:
            raise DagValidationError(f"Term {term_id!r} not listed in {provider_id}.defines_terms")

    for nid, defs in defined_terms_map.items():
        for term_id in defs:
            if terms_catalog.get(term_id) != nid:
                raise DagValidationError(f"Node {nid} defines_terms entry {term_id!r} not mapped in terms_catalog")

    required_providers: dict[str, set[str]] = {nid: set() for nid in node_order}
    for nid in node_order:
        node = node_by_id[nid]
        bucket = node["bucket"]
        for term_id in node["holds_on"]:
            provider_id = terms_catalog.get(term_id)
            if provider_id is None:
                raise DagValidationError(f"Node {nid} holds_on unresolved term {term_id!r}")
            provider_bucket = node_by_id[provider_id]["bucket"]
            if bucket != "IMAGINED" and provider_bucket != "OWED":
                raise DagValidationError(
                    f"{bucket} node {nid} cannot depend on term {term_id!r} from {provider_bucket} node {provider_id}"
                )
            if provider_id != nid and provider_bucket == "OWED":
                required_providers[nid].add(provider_id)

    # Validate edges, endpoints, bidirectional lists, epistemic rules, and Kahn acyclicity
    seen_edge_ids: set[str] = set()
    seen_pairs: set[tuple[str, str]] = set()
    expected_out: dict[str, list[str]] = {nid: [] for nid in node_order}
    expected_in: dict[str, list[str]] = {nid: [] for nid in node_order}
    actual_providers: dict[str, set[str]] = {nid: set() for nid in node_order}
    adj: dict[str, list[str]] = {nid: [] for nid in node_order}
    indegree: dict[str, int] = {nid: 0 for nid in node_order}
    edge_kind_counts = {k: 0 for k in ALLOWED_EDGE_KINDS}

    for idx, edge in enumerate(edges):
        if not isinstance(edge, dict):
            raise DagValidationError(f"Edge #{idx} must be an object")
        errors = sorted(edge_validator.iter_errors(edge), key=lambda e: list(e.path))
        if errors:
            first = errors[0]
            raise DagValidationError(
                f"Edge #{idx} ({edge.get('edge_id', '?')}) failed dag_v2 EdgeTransitionV2 schema: {first.message}"
            )
        eid = edge["edge_id"]
        from_id = edge["from_id"]
        to_id = edge["to_id"]
        kind = edge["kind"]
        if eid in seen_edge_ids:
            raise DagValidationError(f"Duplicate edge_id: {eid}")
        seen_edge_ids.add(eid)
        if kind not in ALLOWED_EDGE_KINDS:
            raise DagValidationError(f"Edge {eid} uses disallowed kind {kind!r}")
        if eid != f"EDGE::{from_id}::{kind}::{to_id}":
            raise DagValidationError(f"Edge id {eid!r} does not match endpoints/kind")
        if from_id not in node_by_id or to_id not in node_by_id:
            raise DagValidationError(f"Edge {eid} has unknown endpoint")
        if from_id == to_id:
            raise DagValidationError(f"Self-loop forbidden on {from_id}")
        if (from_id, to_id) in seen_pairs:
            raise DagValidationError(f"Duplicate edge pair ({from_id}, {to_id})")
        seen_pairs.add((from_id, to_id))

        _check_claim_hygiene(edge["note"], f"edge[{eid}].note")
        if "note_sha256" in edge and _sha256_text(edge["note"]) != edge["note_sha256"]:
            raise DagValidationError(f"Edge {eid} note_sha256 mismatch")

        src_bucket = node_by_id[from_id]["bucket"]
        dst_bucket = node_by_id[to_id]["bucket"]
        if src_bucket == "IMAGINED" and dst_bucket != "IMAGINED":
            raise DagValidationError(
                f"Epistemic ordering violation: {dst_bucket} node {to_id} cannot depend on IMAGINED node {from_id}"
            )
        if dst_bucket == "DERIVED" and src_bucket == "OWED" and kind != "supplies_terms":
            raise DagValidationError(
                f"Edge from OWED {from_id} to DERIVED {to_id} must have kind 'supplies_terms', got {kind!r}"
            )
        if kind == "supplies_terms":
            if src_bucket != "OWED":
                raise DagValidationError(f"supplies_terms edge {eid} source {from_id} must be OWED")
            actual_providers[to_id].add(from_id)
            terms_applied = set(edge["terms_applied"])
            if not terms_applied:
                raise DagValidationError(f"supplies_terms edge {eid} must declare non-empty terms_applied")
            expected_terms = {
                t for t in node_by_id[to_id]["holds_on"] if terms_catalog.get(t) == from_id
            }
            if terms_applied != expected_terms:
                raise DagValidationError(
                    f"supplies_terms edge {eid} terms_applied {sorted(terms_applied)} != {sorted(expected_terms)}"
                )

        expected_out[from_id].append(eid)
        expected_in[to_id].append(eid)
        adj[from_id].append(to_id)
        indegree[to_id] += 1
        edge_kind_counts[kind] += 1

    for nid in node_order:
        node = node_by_id[nid]
        if sorted(node["outgoing_edge_ids"]) != sorted(expected_out[nid]):
            raise DagValidationError(f"Node {nid} outgoing_edge_ids mismatch")
        if sorted(node["incoming_edge_ids"]) != sorted(expected_in[nid]):
            raise DagValidationError(f"Node {nid} incoming_edge_ids mismatch")
        missing_p = sorted(required_providers[nid] - actual_providers[nid])
        if missing_p:
            raise DagValidationError(f"Node {nid} missing supplies_terms edge(s) from: {missing_p}")
        extra_p = sorted(actual_providers[nid] - required_providers[nid])
        if extra_p:
            raise DagValidationError(f"Node {nid} has extra supplies_terms edge(s) from: {extra_p}")

    # Kahn's topological sort
    queue = deque(nid for nid in node_order if indegree[nid] == 0)
    visited = 0
    while queue:
        curr = queue.popleft()
        visited += 1
        for nxt in adj[curr]:
            indegree[nxt] -= 1
            if indegree[nxt] == 0:
                queue.append(nxt)
    if visited != len(node_order):
        cycle_nodes = [nid for nid in node_order if indegree[nid] > 0]
        raise DagValidationError(f"Cycle detected in DAG involving nodes: {cycle_nodes}")

    # Counts check
    counts = data["counts"]
    if counts.get("nodes") != len(node_order) or counts.get("edges") != len(edges):
        raise DagValidationError("Top-level counts.nodes or counts.edges mismatch")
    if counts.get("terms_catalog") != len(terms_catalog):
        raise DagValidationError("Top-level counts.terms_catalog mismatch")
    if counts.get("lean_modules") != len(lean_inventory):
        raise DagValidationError("Top-level counts.lean_modules mismatch")
    for match in re.finditer(r"(\d+)\s+total\s+nodes\b", scope["supports"], re.IGNORECASE):
        cited_nodes = int(match.group(1))
        if cited_nodes != len(node_order) or cited_nodes != counts.get("nodes"):
            raise DagValidationError(
                f"claim_hygiene_scope.supports cites {cited_nodes} total nodes, expected {len(node_order)}"
            )

    # Claim ledger 1:1 parity check
    ledger_claim_ids = _load_ledger_claim_ids(ledger_path)
    missing_claims = [cid for cid in ledger_claim_ids if cid not in covered_refs]
    if missing_claims:
        raise DagValidationError(f"DAG missing claim IDs from paper_claim_ledger.md: {missing_claims}")
    missing_decisions = [did for did in REQUIRED_DECISION_IDS if did not in covered_refs]
    if missing_decisions:
        raise DagValidationError(f"DAG missing decision IDs: {missing_decisions}")

    return ValidationSummary(
        valid=True,
        schema_version=data["schema_version"],
        total_nodes=len(node_order),
        bucket_counts=bucket_counts,
        total_edges=len(edges),
        edge_kind_counts=edge_kind_counts,
        lean_modules_verified=len(lean_inventory),
        lean_theorems_bound=lean_theorems_bound,
        rust_checks_bound=rust_checks_bound,
        claims_covered=len(ledger_claim_ids),
        decisions_covered=len(REQUIRED_DECISION_IDS),
    )


def validate_dag_file(dag_path: pathlib.Path = DEFAULT_DAG_PATH) -> ValidationSummary:
    data = json.loads(dag_path.read_text(encoding="utf-8"))
    return validate_dag_data(data)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Validate the canonical Moscow Operads derivation DAG.")
    parser.add_argument(
        "--dag",
        type=pathlib.Path,
        default=DEFAULT_DAG_PATH,
        help="Path to derivation_dag.json",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Print structured JSON summary in addition to VALID",
    )
    args = parser.parse_args(argv)
    try:
        summary = validate_dag_file(args.dag)
    except (OSError, json.JSONDecodeError, DagValidationError) as exc:
        print(f"INVALID: {exc}", file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(summary.__dict__, indent=2, sort_keys=True))
    else:
        print("VALID")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
