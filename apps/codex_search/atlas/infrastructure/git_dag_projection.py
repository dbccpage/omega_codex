"""Bounded, committed Git inputs for the PostgreSQL DAG index.

The projection indexes the complete claim/edge catalog, receipts and canonical
five-field claim sections. Historical prose and the paper library are outside
this refresh; exact additional source bytes remain fetchable at the Git revision.
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
from collections import defaultdict
from collections.abc import Callable, Collection, Iterator
from contextlib import contextmanager
from functools import lru_cache
from pathlib import Path, PurePosixPath
from typing import Any

from apps.codex_search.atlas.domain.services import (
    CARD_FIELDS,
    build_result_cards,
    canonical_claim,
    card_fields,
    classify_source_file,
    dag_source_lines,
    parse_subject_taxonomy,
    resolve_evidence_state,
    split_markdown_sections,
)
from apps.codex_search.atlas.infrastructure.git_adapter import SubprocessGitRepository

PROJECTION_VERSION = "omega_codex.direct_git_dag/1"
INPUT_SCOPE = (
    "Committed DAG v1/v2, terms, taxonomy, referenced receipt bytes and canonical "
    "five-field claim sections; additional historical prose and paper ingestion excluded"
)
MAX_BLOB_BYTES = 32 * 1024 * 1024
_CURRENT_F2_CHECKS = {
    "code/rust/checks/checks_g09/tests/test_f2_fundamental_calculus.rs",
    "code/rust/checks/checks_g09/tests/test_f2_dyadic_schedules.rs",
    "code/rust/checks/checks_g07/tests/test_f2_score_bounds.rs",
}


def canonical_bytes(value: Any) -> bytes:
    return json.dumps(
        value, sort_keys=True, ensure_ascii=False, separators=(",", ":")
    ).encode("utf-8")


def sha256(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def locator_moves(entries: Collection[str], read: Callable[[str], bytes]) -> dict[str, str]:
    """Resolve the explicit file moves used to publish native DAG locators."""
    moves = json.loads(read("dag/derivations/lean_receipt_relocations.json"))
    for path, old, new in [
        ("code/rust/physics_inventory/relocation_map.jsonl", "from", "to"),
        ("code/rust/physics_inventory/flattening_map.jsonl", "source", "target"),
    ]:
        if path in entries:
            for line in read(path).splitlines():
                if line:
                    row = json.loads(line)
                    if row[old] != row[new]:
                        moves[row[old]] = row[new]
    for path in list(moves):
        target, seen = path, set()
        while target in moves and moves[target] != target:
            if target in seen:
                raise ValueError("Relocation cycle")
            seen.add(target)
            target = moves[target]
        moves[path] = target
    return moves


def locator_binding(artifact: dict, entries: Collection[str], current_path: Callable[[str], str]):
    """Return the recorded path, resolved path, expected digest and published health."""
    kind = artifact["kind"]
    path = artifact.get("path") if kind == "local_disk" else artifact.get("file")
    digest = artifact.get("content_sha256") or artifact.get("source_sha256")
    if kind == "rust_check":
        path = artifact.get("receipt_path")
        digest = artifact.get("bound_sha256")
    if not path:
        return path, None, digest, "UNVERIFIED_EXTERNAL"
    actual = current_path(path)
    return path, actual, digest, "PRESENT" if actual in entries else "MISSING"


def _f2_manifest_paths(declaration: str) -> dict[str, str]:
    """Resolve the two match-arm forms used by committed Rust recorders."""
    match = re.fullmatch(
        r'\s*let\s+(family|\(edition,\s*family\))\s*=\s*match\s+check\s*\{(.*?)'
        r'_\s*=>\s*return None,\s*\};\s*Some\(format!\("([^"\\]+)"\)\)\s*',
        declaration, re.DOTALL,
    )
    if match is None:
        raise ValueError("Unsupported F2 manifest declaration")
    binding, arms, template = match.groups()
    versioned = binding != "family"
    path_format = r"dag/v2/receipts/f2_replay_sources/(?:v(?:[0-9]+|\{edition\})/)?\{family\}\.json"
    if not re.fullmatch(path_format, template) or versioned != ("{edition}" in template):
        raise ValueError("Unsupported F2 manifest path template")
    family = r'"(?P<family>[a-z0-9_]+)"'
    value = r'\(\s*(?P<edition>[0-9]+),\s*' + family + r'\s*\)' if versioned else family
    arm = re.compile(r'\s*"(?P<check>[^"\\]+)"\s*=>\s*' + value + r',\s*')
    paths = {}
    arms = arms.strip()
    position = 0
    while position < len(arms):
        row = arm.match(arms, position)
        if row is None or row["check"] in paths:
            raise ValueError("Unsupported or repeated F2 manifest match arm")
        path = template.replace("{family}", row["family"])
        if versioned:
            path = path.replace("{edition}", row["edition"])
        paths[row["check"]] = path
        position = row.end()
    return paths


class GitDagProjection:
    """Read one fixed Git tree without staged files, JSONL files or blob-body caches."""

    def __init__(
        self,
        revision: str,
        entries: dict,
        read_blob: Any,
        repo_root: Path | None = None,
    ) -> None:
        self.repo_root = repo_root
        self.revision = revision
        self.entries = entries
        self._read = read_blob
        self.optional_json = lru_cache(maxsize=16)(self._optional_json)
        self.digest = lru_cache(maxsize=65536)(self._digest)
        self.historical_digest = lru_cache(maxsize=4096)(self._historical_digest)
        self.read_count = 0
        self.max_read_bytes = 0
        self.dag_raw = self.read("dag/derivation_dag.json")
        self.dag_sha256 = sha256(self.dag_raw)
        self.dag = json.loads(self.dag_raw)
        self.nodes = {n["id"]: n for n in self.dag["nodes"]}
        if len(self.nodes) != len(self.dag["nodes"]):
            raise ValueError("Duplicate DAG claim ID")
        self.incoming: dict[str, list] = defaultdict(list)
        self.outgoing: dict[str, list] = defaultdict(list)
        for edge in self.dag["edges"]:
            if edge["from"] not in self.nodes or edge["to"] not in self.nodes:
                raise ValueError("Dangling DAG edge")
            self.incoming[edge["to"]].append(edge)
            self.outgoing[edge["from"]].append(edge)
        self.definers: dict[str, list] = defaultdict(list)
        for node in self.nodes.values():
            node["defines_terms"] = node.get("defines_terms") or []
            for term in node["defines_terms"]:
                self.definers[term].append(node["id"])
        self.manifest = self.json("dag/v2/manifest.json")
        if self.manifest.get("migrated_from_v1_sha256") != self.dag_sha256:
            raise ValueError("DAG v2 manifest does not bind the committed v1 graph")
        self.v2 = {}
        for node in self.records("dag/v2/nodes/"):
            identifier = node["id"]
            if identifier in self.v2:
                raise ValueError(f"Duplicate DAG v2 node ID: {identifier}")
            self.v2[identifier] = node
        if set(self.v2) != set(self.nodes):
            raise ValueError("DAG v1 and v2 claim catalogs differ")
        for identifier, node in self.v2.items():
            if node["statement"] != self.nodes[identifier]["statement"]:
                raise ValueError(f"Statement differs between v1/v2: {identifier}")
            for key in ("holds_on", "defines_terms"):
                if set(node.get(key) or []) != set(
                    self.nodes[identifier].get(key) or []
                ):
                    raise ValueError(f"Term links differ between v1/v2: {identifier}")
            if sha256(node["statement"].encode()) != node["statement_sha256"]:
                raise ValueError(f"Stale statement hash: {identifier}")
        self.moves = locator_moves(entries, self.read)
        self.taxonomy = parse_subject_taxonomy(
            self.read("dag/taxonomy/dag_subjects.tsv").decode(),
            self.json("dag/taxonomy/vocabulary.json"),
            [
                self.json(p)
                for p in sorted(entries)
                if p.startswith("dag/taxonomy/vocabulary_extensions/")
                and p.endswith(".json")
            ],
        )
        self.pointers: dict[str, list] = defaultdict(list)
        for identifier, kind, line in dag_source_lines(self.dag_raw):
            self.pointers[identifier].append(
                (
                    (2, line),
                    {
                        "kind": kind,
                        "source_path": "dag/derivation_dag.json",
                        "source_blob_sha256": self.dag_sha256,
                        "line_span": [line, line],
                    },
                )
            )
        self.witnesses: dict[str, list] = defaultdict(list)
        self.section_paths: list[str] = []
        self.file_owners: dict[str, set[str]] = defaultdict(set)
        for identifier, node in self.nodes.items():
            arts = node.get("artifacts", {})
            for path in [*(arts.get("doc_refs") or []), arts.get("derivation_md")]:
                if path:
                    self.file_owners[self.current_path(path)].add(identifier)
        self._scan_claim_sections()
        self.evidence = {}
        audit_nodes = (
            self.optional_json("dag/tripartite_correspondence_audit.json") or {}
        ).get("nodes", [])
        audit_by_id = {n["id"]: n for n in audit_nodes}
        self.recorded_gate_environments = self._recorded_gate_environments(audit_nodes)
        self._f2_specs: tuple[dict[str, str], set[str]] | None = None
        tracked = set(entries)
        for identifier, node in self.nodes.items():
            checked = []
            for artifact in self.v2[identifier]["artifacts"]:
                if artifact["kind"] != "rust_check" or not artifact.get("receipt_path"):
                    continue
                receipt_path = artifact["receipt_path"]
                valid = self.rust_receipt_matches(identifier, artifact)
                checked.append(
                    {
                        "receipt": receipt_path,
                        "check": artifact.get("file"),
                        "status": "MUTATION_EXECUTION_VERIFIED"
                        if valid
                        else "UNVERIFIED",
                        "commit_binding": "MATCH" if valid else "UNVERIFIED",
                    }
                )
            source_audit = audit_by_id.get(identifier, {})
            audit = {
                identifier: {
                    "classification": source_audit.get(
                        "classification", "UNCLASSIFIED"
                    ),
                    "facets": {
                        "lean_4": source_audit.get("facets", {}).get("lean_4", {})
                    },
                    "gated_execution_summary": "VERIFIED" if checked else "NONE",
                    "gated_checks": checked,
                }
            }
            self.evidence[identifier] = resolve_evidence_state(
                identifier,
                self.nodes,
                audit,
                self.incoming,
                tracked,
                self.moves,
                self.optional_json,
                self.digest,
            ).to_dict()
            if checked and self.evidence[identifier]["rust_current_receipt"]:
                bound_keys = {
                    key
                    for item in checked
                    for key in (self.optional_json(item["receipt"]) or {}).get(
                        "bound_sha256", {}
                    )
                }
                if any(self.current_path(row["check"]) in _CURRENT_F2_CHECKS
                       for row in checked) and any(
                           key.startswith("dag/v2/receipts/f2_replay_sources/")
                           for key in bound_keys
                       ):
                    self.evidence[identifier]["receipt_binding_scope"] = (
                        "EXPLICIT_CURRENT_MANIFEST_HELPER_AND_RECORDER"
                    )
        # Commit identity binds the entire input tree, including referenced receipts.
        project_root = Path(__file__).resolve().parents[4]
        source_files = {
            Path(__file__),
            Path(__file__).with_name("postgres_git_dag_sync.py"),
            Path(__file__).parents[1] / "postgres_dag_sync_schema.sql",
            Path(__file__).with_name("git_adapter.py"),
            project_root / "apps/codex_studio/backend/infrastructure/filesystem/corpus_reader.py",
            project_root / "apps/codex_studio/backend/infrastructure/persistence/ingest_repository.py",
        }
        # Bind the row-producing domain/model closure, including chunk, taxonomy,
        # claim-content hashing and Studio temporal relvar definitions.
        for directory in (
            Path(__file__).parents[1] / "domain",
            project_root / "apps/codex_studio/backend/domain",
        ):
            source_files.update(directory.rglob("*.py"))
        source_files = sorted(source_files, key=lambda p: p.relative_to(project_root).as_posix())
        self.projector_sha256 = sha256(
            canonical_bytes(
                [
                    (p.relative_to(project_root).as_posix(), sha256(p.read_bytes()))
                    for p in source_files
                ]
            )
        )
        self.input_sha256 = sha256(
            canonical_bytes(
                {
                    "projector_sha256": self.projector_sha256,
                    "revision": revision,
                    "projection_version": PROJECTION_VERSION,
                    "tree": [(p, meta[1]) for p, meta in sorted(entries.items())],
                    "scope": INPUT_SCOPE,
                }
            )
        )

    def read(self, path: str) -> bytes:
        pure = PurePosixPath(path)
        if (
            pure.is_absolute()
            or any(p in {".", ".."} for p in path.split("/"))
            or "\\" in path
        ):
            raise ValueError(f"Unsafe Git source path: {path}")
        if path not in self.entries:
            raise ValueError(f"Missing committed source: {path}")
        mode, _, size = self.entries[path]
        if mode not in {"100644", "100755"}:
            raise ValueError(f"Non-regular committed source: {path}")
        if size > MAX_BLOB_BYTES:
            raise ValueError(f"Committed source exceeds bounded blob limit: {path}")
        raw = self._read(path)
        self.read_count += 1
        self.max_read_bytes = max(self.max_read_bytes, len(raw))
        return raw

    def json(self, path: str) -> Any:
        return json.loads(self.read(path))

    def _optional_json(self, path: str) -> Any:
        return self.json(path) if path in self.entries else None

    def _digest(self, path: str) -> str:
        return sha256(self.read(path))

    def current_path(self, path: str) -> str:
        return self.moves.get(path, path)

    def records(self, prefix: str) -> Iterator[dict]:
        for path in sorted(self.entries):
            if path.startswith(prefix) and path.endswith(".json"):
                yield self.json(path)

    def _recorded_gate_environments(self, audit_nodes: list[dict]) -> dict[str, dict[str, str]]:
        """Use the native audit's declared gate names, never the receipt's own names."""
        expected: dict[str, dict[str, str]] = {}
        for node in audit_nodes:
            mechanism = node.get("facets", {}).get("mechanization", {})
            for row in mechanism.get("gated_checks") or node.get("gated_checks", []):
                check, names = row.get("check"), row.get("gate_env")
                if not isinstance(check, str) or not isinstance(names, list) or not names:
                    continue
                if any(not isinstance(name, str) or not re.fullmatch(r"OMEGA_TEST_[A-Z0-9_]+", name)
                       for name in names):
                    continue
                check = self.current_path(check)
                environment = dict.fromkeys(names, "1")
                if check in expected and expected[check] != environment:
                    raise ValueError(f"Native audit has conflicting gate environments: {check}")
                expected[check] = environment
        return expected

    def _f2_manifest(self, check: str) -> str | None:
        """Read the supported current F2 families and wiring from their Rust recorder."""
        if self._f2_specs is None:
            recorder = "code/rust/checks/checks_g07/gated_execution.rs"
            if recorder not in self.entries:
                self._f2_specs = ({}, set())
            else:
                source = self.read(recorder).decode("utf-8")
                declaration = re.search(
                    r"fn current_f2_manifest\([^)]*\)\s*->\s*Option<String>\s*\{(.*?)\n\}",
                    source, re.DOTALL,
                )
                if declaration is None:
                    self._f2_specs = ({}, set())
                else:
                    paths = _f2_manifest_paths(declaration[1])
                    body = re.search(r"pub fn bound_files\(.*?(?=pub fn expected_command)", source, re.DOTALL)
                    wiring = re.findall(r"for file in\s*\[(.*?)\]\s*\{", body[0], re.DOTALL) if body else []
                    if len(wiring) != 1:
                        raise ValueError("Cannot read the current F2 binding declaration from the recorder")
                    fixed_paths = set(re.findall(r'"([^"\\]+)"', wiring[0]))
                    if recorder not in fixed_paths:
                        raise ValueError("Current F2 recorder declaration does not bind itself")
                    self._f2_specs = (paths, fixed_paths)
        return self._f2_specs[0].get(check)

    @staticmethod
    def _safe_binding_path(path: Any) -> bool:
        return (isinstance(path, str) and bool(path) and ":" not in path and "\\" not in path
                and not PurePosixPath(path).is_absolute()
                and all(part not in {"", ".", ".."} for part in path.split("/")))

    def _complete_f2_bindings(self, identifier: str, check: str, bound: dict) -> bool:
        if check not in _CURRENT_F2_CHECKS:
            return True
        try:
            manifest_path = self._f2_manifest(check)
        except (ValueError, UnicodeError):
            return False
        if manifest_path is None:
            return False
        if manifest_path not in self.entries:
            return False
        manifest = self.optional_json(manifest_path)
        inputs = manifest.get("inputs") if isinstance(manifest, dict) else None
        if not isinstance(inputs, list) or not inputs:
            return False
        resolved = {self.current_path(path): digest for path, digest in bound.items()}
        required = {check, manifest_path, *self._f2_specs[1]}
        declared = set()
        for entry in inputs:
            if not isinstance(entry, dict):
                return False
            path, digest = entry.get("path"), entry.get("sha256")
            if (not self._safe_binding_path(path) or path not in self.entries or path in declared
                    or not isinstance(digest, str) or not re.fullmatch("[0-9a-f]{64}", digest)
                    or resolved.get(path) != digest):
                return False
            declared.add(path)
        required.update(declared)
        provenance = manifest.get("current_replay_sources", {})
        if not isinstance(provenance, dict):
            return False
        canonical = provenance.get("canonical_manifest_path")
        canonical_digest = provenance.get("canonical_manifest_sha256")
        if (not self._safe_binding_path(canonical) or canonical not in self.entries
                or not isinstance(canonical_digest, str) or not re.fullmatch("[0-9a-f]{64}", canonical_digest)
                or resolved.get(canonical) != canonical_digest):
            return False
        required.add(canonical)
        for node in self.nodes.values():
            arts = node.get("artifacts", {})
            checks = arts.get("rust_checks") or []
            if node["id"] == identifier or any(self.current_path(value) == check for value in checks):
                required.update(self.current_path(arts[key]) for key in ("lean_file", "receipt_json") if arts.get(key))
        return required <= set(resolved)

    def rust_receipt_matches(self, identifier: str, artifact: dict) -> bool:
        path = artifact["receipt_path"]
        if path not in self.entries:
            return False
        receipt = self.optional_json(path) or {}
        if receipt.get("schema") != "omega_codex.gated_execution_receipt/2":
            return False
        if (
            artifact.get("bound_sha256")
            and self.digest(path) != artifact["bound_sha256"]
        ):
            raise ValueError(f"Rust receipt bytes differ: {identifier}")
        if receipt.get("result") != "PASS" or identifier not in receipt.get(
            "nodes", []
        ):
            return False
        if type(receipt.get("tests_run")) is not int or receipt["tests_run"] <= 0:
            return False
        if any(
            type(receipt.get(k)) is not int or receipt[k] != 0
            for k in ("exit_code", "errors", "failures", "skipped")
        ):
            return False
        if receipt.get("worktree_clean_for_bound_files") is not True:
            return False
        commit = receipt.get("commit")
        if not isinstance(commit, str) or not re.fullmatch("[0-9a-f]{40}", commit):
            return False
        check = receipt.get("check", "")
        check_path = PurePosixPath(check)
        command = [
            "cargo",
            "test",
            "--offline",
            "--manifest-path",
            str(check_path.parent.parent / "Cargo.toml"),
            "--test",
            check_path.stem,
            "--",
            "--nocapture",
        ]
        if check_path.stem in {
            "test_f2_fundamental_calculus",
            "test_f2_interval_domain",
            "test_f2_registration",
        }:
            command.append("--include-ignored")
        if receipt.get("command") != command:
            return False
        pin = self.read("lean-toolchain").decode().strip().rsplit(":v", 1)[-1]
        actual_lean = re.search(
            r"\bversion ([^,\s)]+)", str(receipt.get("lean_version", ""))
        )
        if not actual_lean or actual_lean[1] != pin:
            return False
        if not re.fullmatch(
            r"(?:rustc )?[0-9]+\.[0-9]+\.[0-9]+.*",
            str(receipt.get("rustc_version", "")),
        ):
            return False
        bound = receipt.get("bound_sha256")
        if (
            not isinstance(bound, dict)
            or not bound
            or receipt.get("check") not in bound
        ):
            return False
        if self.current_path(receipt["check"]) != artifact["file"]:
            return False
        expected_environment = self.recorded_gate_environments.get(artifact["file"])
        if not expected_environment or receipt.get("environment") != expected_environment:
            return False
        if not self._complete_f2_bindings(identifier, artifact["file"], bound):
            return False
        return all(
            self.current_path(p) in self.entries
            and self.digest(self.current_path(p)) == digest
            and self.historical_digest(commit, p) == digest
            for p, digest in bound.items()
        )

    def _historical_digest(self, commit: str, path: str) -> str | None:
        try:
            size = int(
                subprocess.check_output(
                    ["git", "cat-file", "-s", f"{commit}:{path}"],
                    cwd=self.repo_root,
                    stderr=subprocess.DEVNULL,
                )
            )
            if size > MAX_BLOB_BYTES:
                return None
            raw = subprocess.check_output(
                ["git", "cat-file", "blob", f"{commit}:{path}"],
                cwd=self.repo_root,
                stderr=subprocess.DEVNULL,
            )
            return sha256(raw)
        except (subprocess.CalledProcessError, ValueError):
            return None

    def _scan_claim_sections(self) -> None:
        for path in sorted(self.entries):
            if not path.startswith("dag/derivations/") or not path.endswith(".md"):
                continue
            owners = sorted(self.file_owners.get(path, set()))
            classification = classify_source_file(path, owners, self.nodes)
            if (
                classification.edition != "active_codex"
                or classification.role != "derivation_text"
            ):
                continue
            found = False
            raw = self.read(path)
            for section in split_markdown_sections(raw.decode("utf-8")):
                sec = section.to_dict()
                identifier = canonical_claim([sec["heading"]])
                if (
                    identifier not in self.nodes
                    or tuple(card_fields(sec)) != CARD_FIELDS
                ):
                    continue
                found = True
                first, last = sec["line_span"]
                self.pointers[identifier].insert(
                    0,
                    (
                        (0, first),
                        {
                            "kind": "canonical_card",
                            "source_path": path,
                            "source_blob_sha256": sha256(raw),
                            "line_span": [first, last],
                        },
                    ),
                )
                for offset, line in enumerate(sec["body"].splitlines()):
                    stripped = line.strip()
                    for kind in ("countermodel", "obstructs"):
                        if stripped.lower().startswith(kind + ":"):
                            self.witnesses[identifier].append(
                                {
                                    "kind": kind,
                                    "text": stripped.split(":", 1)[1].strip(),
                                    "source_path": path,
                                    "line": first + offset,
                                    "source_blob_sha256": sha256(raw),
                                }
                            )
            if found:
                self.section_paths.append(path)

    def cards(self) -> Iterator[dict]:
        for identifier in sorted(self.nodes):
            node = self.nodes[identifier]
            card = build_result_cards(
                {"nodes": [node]},
                self.nodes,
                {},
                self.incoming,
                self.outgoing,
                self.definers,
                self.evidence,
                self.revision,
                self.pointers,
                self.witnesses,
                self.taxonomy,
            )[0].to_dict()
            v2 = self.v2[identifier]
            card.update(
                {
                    key: v2[key]
                    for key in (
                        "outgoing_edge_ids",
                        "incoming_edge_ids",
                        "gate_status",
                        "statement_sha256",
                        "revision",
                    )
                }
            )
            card["node_revision"] = v2["revision"]
            card["projection_scope"] = INPUT_SCOPE
            card["claim_alignment"] = v2.get("claim_alignment", {})
            yield card

    def sections(self) -> Iterator[dict]:
        for identifier in sorted(self.nodes):
            pointer = next(
                p for _, p in self.pointers[identifier] if p["kind"] == "dag_statement"
            )
            yield {
                "section_id": f"dag:{identifier}:statement",
                "source_path": pointer["source_path"],
                "source_blob_sha256": pointer["source_blob_sha256"],
                "snapshot_revision": self.revision,
                "line_span": pointer["line_span"],
                "heading_path": [identifier],
                "asserted_claims": [identifier],
                "mentioned_claims": [],
                "edition": "active_codex",
                "body": self.nodes[identifier]["statement"],
                "raw_body": self.nodes[identifier]["statement"],
                "text": self.nodes[identifier]["statement"],
                "holds_on": self.nodes[identifier].get("holds_on", []),
                "source_category": "omega_codex",
                "role": "dag_statement",
                "section_status": self.nodes[identifier].get("status_detail", ""),
                "embedding_text_sha256": sha256(
                    self.nodes[identifier]["statement"].encode()
                ),
                "kind": "dag_statement",
            }
        for path in self.section_paths:
            raw = self.read(path)
            for section in split_markdown_sections(raw.decode("utf-8")):
                sec = section.to_dict()
                identifier = canonical_claim([sec["heading"]])
                if identifier in self.nodes and tuple(card_fields(sec)) == CARD_FIELDS:
                    yield {
                        **sec,
                        "section_id": f"claim:{path}:{sec['line_span'][0]}",
                        "source_path": path,
                        "source_blob_sha256": sha256(raw),
                        "snapshot_revision": self.revision,
                        "asserted_claims": [identifier],
                        "mentioned_claims": [],
                        "edition": "active_codex",
                        "kind": "canonical_card",
                        "raw_body": sec["body"],
                        "text": sec["body"],
                        "holds_on": self.nodes[identifier].get("holds_on", []),
                        "source_category": "omega_codex",
                        "role": "derivation_text",
                        "section_status": self.nodes[identifier].get(
                            "status_detail", ""
                        ),
                        "embedding_text_sha256": sha256(sec["body"].encode()),
                    }

    def receipt_files(self) -> Iterator[tuple[str, bytes]]:
        paths = set()
        for node in self.v2.values():
            for art in node["artifacts"]:
                if art.get("receipt_path"):
                    paths.add(art["receipt_path"])
        paths.update(
            p
            for p in self.entries
            if p.startswith("dag/v2/receipts/") and p.endswith(".json")
        )
        for actual in sorted({self.current_path(path) for path in paths}):
            if actual not in self.entries:
                raise ValueError(f"Missing referenced receipt: {actual}")
            yield actual, self.read(actual)


@contextmanager
def committed_dag(
    repo_root: Path, revision: str = "HEAD"
) -> Iterator[GitDagProjection]:
    repo = SubprocessGitRepository(repo_root)
    rev = repo.resolve_commit(revision).unwrap()
    entries = repo.list_tree_blobs(rev, include_sizes=True).unwrap()
    with repo.open_snapshot_blobs(rev) as result:
        _, read_blob = result.unwrap()
        projection = None
        try:
            projection = GitDagProjection(rev, entries, read_blob, repo_root)
            yield projection
        finally:
            if projection is not None:
                projection.optional_json.cache_clear()
                projection.digest.cache_clear()
                projection.historical_digest.cache_clear()
