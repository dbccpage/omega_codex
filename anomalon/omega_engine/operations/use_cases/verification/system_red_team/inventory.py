"""Pinned whole-tree census and review queue; never a security certification.

Reuse the existing Git-object/dependency reader without widening its shipped
Symbol Game manifest or changing any production acceptance policy.
AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import re
from collections import Counter, defaultdict
from pathlib import Path, PurePosixPath
from typing import Any

from anomalon.omega_engine.operations.use_cases.verification import (
    fail_closed_audit,
)
from anomalon.omega_engine.operations.use_cases.verification import (
    symbol_game_attack_surface as objects,
)

SCHEMA = "omega.system-red-team.inventory.v1"
VERSION = "1.0.0"
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
FOCUS = {
    ".agents": "agent-governance",
    ".claude": "agent-host-mirror",
    ".codex": "agent-host-mirror",
    "omega_engine/crates_rs": "native-engine",
    "omega_engine_woland": "woland",
    "anomalon/omega_engine/operads": "oewas",
    "omega_engine_governance": "governance",
    "anomalon/omega_engine/operations": "operations",
    "anomalon/omega_engine/pfp": "symbol-game",
    "anomalon/omega_engine/os": "oeos",
    "omega_engine_agentic_research_swarm": "providers",
    "omega_engine_providers": "providers",
}
CODE_SUFFIXES = {".py", ".rs", ".ts", ".tsx", ".js", ".jsx", ".lean", ".ps1", ".sh"}
OUTPUTS = (
    "inventory.jsonl", "static_observations.jsonl",
    "test_candidates.jsonl", "contract_obligations.jsonl",
)


def encoded(value: Any) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":"), allow_nan=False) + "\n").encode("utf-8")


def owner(path: str) -> str:
    choices = [(prefix, name) for prefix, name in FOCUS.items()
               if path == prefix or path.startswith(prefix + "/")]
    return max(choices, key=lambda pair: len(pair[0]))[1] if choices else (
        "UNASSIGNED:" + path.split("/")[0]
    )


def roles(path: str, original: str) -> list[str]:
    result = {original}
    pure = PurePosixPath(path)
    if pure.suffix.lower() in CODE_SUFFIXES:
        result.add("code")
    if pure.name in {"SKILL.md", "AGENTS.md"} or path.startswith(".agents/"):
        result.add("agent-instruction-or-control")
    if ("contract" in pure.name.lower() or "contracts" in pure.parts
            or "contracts_packets" in pure.parts or "packet" in pure.name.lower()):
        result.add("contract-or-packet-related")
    return sorted(result)


def observation(path: str, line: int, code: str, detail: str) -> dict:
    identity = f"{path}\0{code}\0{detail}"
    return {
        "id": "OBS-" + hashlib.sha256(identity.encode()).hexdigest()[:20],
        "path": path, "line": line, "code": code, "detail": detail,
        "status": "REVIEW_REQUIRED", "authority_effect": "None",
    }


class _PythonTestCollector(ast.NodeVisitor):
    def __init__(self, path: str, tests: list):
        super().__init__()
        self.path = path
        self.tests = tests
        self.classes = []

    def visit_ClassDef(self, node):
        self.classes.append(node.name)
        self.generic_visit(node)
        self.classes.pop()

    def visit_FunctionDef(self, node):
        if node.name.startswith("test"):
            asserts = sum(isinstance(n, ast.Assert) or (
                isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
                and n.func.attr.startswith("assert")
            ) for n in ast.walk(node))
            self.tests.append({
                "path": self.path, "line": node.lineno,
                "candidate": "::".join([self.path, *self.classes, node.name]),
                "kind": "PYTHON_STATIC_CANDIDATE",
                "direct_assertion_sites": asserts,
                "execution_status": "NOT_COLLECTED",
                "decisive_mutation": "REVIEW_REQUIRED",
                "nonbehavioral_role": None,
            })
        # Nested helpers are not separately collected test nodes.

    visit_AsyncFunctionDef = visit_FunctionDef


def _import_resolution_findings(path: str, source: str, modules: set[str]) -> list:
    findings = []
    aliases = objects._module_aliases(path)
    if not aliases:
        return findings
    for spec in objects._imports_from_ast(source, path):
        candidates = objects._resolve_import_module(path, aliases[0], spec)
        first_party = spec.module.startswith("omega_engine") or spec.level > 0
        if first_party and candidates and not any(c in modules for c in candidates):
            findings.append(observation(
                path, 0, "IMPORT_RESOLUTION_UNVERIFIED", candidates[0]
            ))
    return findings


def _literal_assert_findings(path: str, node) -> list:
    if not isinstance(node, ast.Assert):
        return []
    findings = []
    if isinstance(node.test, ast.Constant) and isinstance(node.test.value, bool) and bool(node.test.value):
        findings.append(observation(path, node.lineno, "LITERAL_TRUE_ASSERT", "assert True"))
    if (isinstance(node.test, ast.BoolOp) and isinstance(node.test.op, ast.Or)
            and any(isinstance(v, ast.Constant) and isinstance(v.value, bool) and bool(v.value)
                    for v in node.test.values)):
        findings.append(observation(path, node.lineno, "TAUTOLOGICAL_OR_TRUE",
                                    "assert expression or True"))
    return findings


def _sensitive_call_findings(path: str, node) -> list:
    if not isinstance(node, ast.Call):
        return []
    name = ast.unparse(node.func)
    if name in {"eval", "exec", "pickle.loads", "yaml.load"}:
        return [observation(path, node.lineno, "SENSITIVE_EXECUTION_SINK", name)]
    return []


def _http_route_findings(path: str, node) -> list:
    if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
        return []
    findings = []
    for decorator in node.decorator_list:
        if (isinstance(decorator, ast.Call)
                and isinstance(decorator.func, ast.Attribute)
                and decorator.func.attr in {"get", "post", "put", "patch", "delete"}
                and decorator.args
                and isinstance(decorator.args[0], ast.Constant)
                and isinstance(decorator.args[0].value, str)):
            findings.append(observation(
                path, node.lineno, "HTTP_ROUTE",
                decorator.func.attr.upper() + " " + decorator.args[0].value
            ))
    return findings


def _walk_python_findings(path: str, tree) -> list:
    findings = []
    for node in ast.walk(tree):
        findings.extend(_literal_assert_findings(path, node))
        findings.extend(_sensitive_call_findings(path, node))
        findings.extend(_http_route_findings(path, node))
    return findings


def python_scan(path: str, raw: bytes, modules: set[str]) -> tuple[list, list]:
    findings, tests = [], []
    try:
        source = objects._decode_python(raw, path)
        tree = ast.parse(source, filename=path)
    except (SyntaxError, objects.CensusError) as error:
        return [observation(path, getattr(error, "lineno", 0) or 0,
                            "PYTHON_PARSE_REFUSED", type(error).__name__)], []
    visitor = fail_closed_audit._Visitor(path)
    visitor.visit(tree)
    findings.extend(observation(f.path, f.line, f.category, f.detail)
                    for f in visitor.findings)
    findings.extend(_import_resolution_findings(path, source, modules))
    findings.extend(_walk_python_findings(path, tree))
    _PythonTestCollector(path, tests).visit(tree)
    return findings, tests


def contract_row(path: str, raw: bytes, digest: str, edges: list) -> dict:
    from omega_engine_governance.contracts.contract_corpus import corpus_item_from_bytes

    item = corpus_item_from_bytes(Path(path), raw, display_root=Path("."))
    parsed = item.parsed or {}
    return {
        "path": path, "sha256": digest,
        "schema_version": parsed.get("schema_version", parsed.get("$schema")),
        "contract_identity": parsed.get("contract_id", parsed.get("id", parsed.get("urn"))),
        "parse_error": item.parse_error,
        "declared_owner": parsed.get("owner", parsed.get("crate")),
        "declared_tests": parsed.get("required_tests", parsed.get("tests", [])),
        "candidate_bindings": edges,
        "producer": "UNVERIFIED", "consumer": "UNVERIFIED",
        "enforcement_point": "UNVERIFIED", "positive_fixture": "UNVERIFIED",
        "negative_fixture": "UNVERIFIED", "execution_evidence": [],
        "status": "PARSE_REFUSED" if item.parse_error else "ENFORCEMENT_REVIEW_REQUIRED",
        "authority_effect": "None",
    }


def _reverse_test_edges(surface, entries):
    reverse_edges = defaultdict(set)
    for record in surface.files:
        for edge in record["dependency_edges"]:
            if edge["target"] in entries:
                reverse_edges[edge["target"]].add(record["path"])
    return reverse_edges


def _inventory_file_row(record, reverse_edges):
    path = record["path"]
    applicable = roles(path, record["role"])
    row = dict(record)
    row.update(
        schema=SCHEMA, roles=applicable, owner=owner(path),
        ownership_status="ROUTING_ONLY_NOT_APPROVED",
        review_status="STATIC_INVENTORIED_NOT_BEHAVIORALLY_REVIEWED",
        tests=sorted(p for p in reverse_edges[path]
                     if PurePosixPath(p).name.startswith("test_")),
        obligation_status="REVIEW_REQUIRED",
        evidence_links=[],
    )
    return row, applicable


def _rust_attribute_sites(path: str, raw: bytes) -> list:
    tests = []
    text = raw.decode("utf-8", errors="strict")
    for number, line in enumerate(text.splitlines(), 1):
        if re.search(r"#\[(?:test|.*::test|ignore)(?:\]|\()", line):
            tests.append({
                "path": path, "line": number, "candidate": f"{path}:{number}",
                "kind": "RUST_ATTRIBUTE_SITE_NOT_COLLECTED_NODE",
                "execution_status": "NOT_COLLECTED",
                "decisive_mutation": "REVIEW_REQUIRED",
                "nonbehavioral_role": None,
            })
    return tests


def _scan_surface_record(path, raw, modules, applicable, record):
    observations = []
    tests = []
    contracts = []
    if raw.startswith(b"\xef\xbb\xbf"):
        observations.append(observation(path, 1, "UTF8_BOM", "BOM present"))
    if path.endswith(".py"):
        found, candidates = python_scan(path, raw, modules)
        observations.extend(found)
        tests.extend(candidates)
    elif path.endswith(".rs"):
        tests.extend(_rust_attribute_sites(path, raw))
    if ("contract-or-packet-related" in applicable
            and path.endswith((".yaml", ".yml", ".json"))):
        contracts.append(contract_row(path, raw, record["sha256"],
                                      record["dependency_edges"]))
    return observations, tests, contracts


def _group_observations(observations):
    grouped = {}
    for row in observations:
        if row["id"] not in grouped:
            grouped[row["id"]] = {**row, "lines": []}
        grouped[row["id"]]["lines"].append(row["line"])
    for row in grouped.values():
        row["lines"] = sorted(set(row["lines"]))
        row["line"] = row["lines"][0]
    return sorted(grouped.values(),
                  key=lambda r: (r["path"].encode(), r["line"], r["id"]))


def build(root: Path, source: str) -> dict[str, bytes]:
    if not HEX40.fullmatch(source):
        raise ValueError("EXACT_COMMIT_REQUIRED")
    entries = objects._tree_entries(root, objects.resolve_commit(root, source))
    if not entries:
        raise ValueError("EMPTY_SCOPE")
    surface = objects.build_manifest(root, source, extra_seed_paths=tuple(entries))
    modules = {alias for path in entries if path.endswith(".py")
               for alias in objects._module_aliases(path)}
    files, observations, tests, contracts = [], [], [], []
    reverse_edges = _reverse_test_edges(surface, entries)
    with objects._BatchBlobReader(root) as reader:
        for record in surface.files:
            path = record["path"]
            raw = reader.read(record["blob_oid"])
            row, applicable = _inventory_file_row(record, reverse_edges)
            files.append(row)
            found, candidates, contract_rows = _scan_surface_record(
                path, raw, modules, applicable, record
            )
            observations.extend(found)
            tests.extend(candidates)
            contracts.extend(contract_rows)
    observations = _group_observations(observations)
    header = {
        "record_type": "header", "schema": SCHEMA, "generator_version": VERSION,
        "authority_effect": "None", "source_commit": source,
        "source_tree": surface.header["baseline_tree"],
        "scope": "EVERY_TRACKED_GIT_BLOB",
        "counts": {"files": len(files), "tracked_files": len(entries),
                   "static_observations": len(observations),
                   "static_test_candidates": len(tests),
                   "contract_document_candidates": len(contracts)},
        "owners": dict(sorted(Counter(r["owner"] for r in files).items())),
        "nonclaims": [
            "Static candidates are not collected or executed test nodes.",
            "Dependency edges are syntactic candidates, not runtime enforcement.",
            "Path-derived ownership is not accepted ownership.",
            "No security, recovery, mathematical or release certification.",
        ],
        "dependency_reader_version": objects.GENERATOR_VERSION,
    }
    payload = {
        "inventory.jsonl": b"".join(encoded(r) for r in [header, *files]),
        "static_observations.jsonl": b"".join(encoded(r) for r in observations),
        "test_candidates.jsonl": b"".join(encoded(r) for r in tests),
        "contract_obligations.jsonl": b"".join(encoded(r) for r in contracts),
    }
    validate(payload)
    return payload


def _validate_inventory_header(header, files):
    if header["schema"] != SCHEMA or header["authority_effect"] != "None":
        raise ValueError("HEADER_BINDING")
    paths = [r["path"] for r in files]
    if paths != sorted(set(paths), key=lambda p: p.encode("utf-8")):
        raise ValueError("DUPLICATE_OR_UNSORTED_PATH")
    if header["counts"]["files"] != len(paths) or header["counts"]["tracked_files"] != len(paths):
        raise ValueError("DENOMINATOR_MISMATCH")
    return paths


def _validate_inventory_edges(files, paths):
    population = set(paths)
    for row in files:
        if (not re.fullmatch(r"[0-9a-f]{64}", row["sha256"])
                or not HEX40.fullmatch(row["blob_oid"])
                or not row["roles"] or not row["attack_lanes"] or not row["owner"]):
            raise ValueError("INCOMPLETE_FILE_BINDING")
        if any(e["target"] not in population and not (
            e["kind"] == "text_reference" and e["target"].startswith("symbol:")
        ) for e in row["dependency_edges"]):
            raise ValueError("BROKEN_EDGE")
    return population


def _validate_sidecars(payload, header, population) -> None:
    for name, count_key in (
        ("static_observations.jsonl", "static_observations"),
        ("test_candidates.jsonl", "static_test_candidates"),
        ("contract_obligations.jsonl", "contract_document_candidates"),
    ):
        sidecar = [json.loads(line) for line in payload[name].splitlines()]
        if len(sidecar) != header["counts"][count_key]:
            raise ValueError("SIDECAR_DENOMINATOR")
        if any(row["path"] not in population for row in sidecar):
            raise ValueError("SIDECAR_OUTSIDE_SCOPE")


def validate(payload: dict[str, bytes]) -> None:
    if set(payload) != set(OUTPUTS):
        raise ValueError("INVENTORY_ARTIFACT_SET")
    rows = [json.loads(line) for line in payload["inventory.jsonl"].splitlines()]
    if not rows or len(rows) < 2:
        raise ValueError("EMPTY_SCOPE")
    header, files = rows[0], rows[1:]
    paths = _validate_inventory_header(header, files)
    population = _validate_inventory_edges(files, paths)
    _validate_sidecars(payload, header, population)


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--source", required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)
    payload = build(args.root.resolve(), args.source)
    if args.check:
        for name, raw in payload.items():
            if not (args.output / name).is_file() or (args.output / name).read_bytes() != raw:
                raise ValueError("CENSUS_DRIFT:" + name)
    else:
        if args.output.exists():
            raise ValueError("NEW_OUTPUT_DIRECTORY_REQUIRED")
        args.output.mkdir(parents=True)
        for name, raw in payload.items():
            (args.output / name).write_bytes(raw)
    print(payload["inventory.jsonl"].splitlines()[0].decode())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
