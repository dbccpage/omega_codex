"""Build The Finite Library graph from the Omega Encyclopedia.

The Library is generated, not authoritative. Markdown ENC entries remain the
human-canonical source; these NDJSON/JSON artifacts expose typed objects,
morphisms, source certificates, and obstruction rows for audit.
"""

from __future__ import annotations

import hashlib
import json
import re
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Any


PROVED_STATUSES = {"PROVED", "PROVED-PROSE", "MECHANIZED"}
ENTRY_LIST_FIELDS = {
    "aliases",
    "sources",
    "uses",
    "lean_refs",
    "conditional_on",
    "impl_refs",
}
GENERATED_VIEWS = [
    "registry.md",
    "indexes/aliases.md",
    "indexes/by_layer.md",
    "indexes/by_source.md",
    "indexes/by_status.md",
    "indexes/dependency_graph.json",
    "indexes/dependency_graph.md",
    "indexes/lean_obligations/rollup.md",
    "indexes/ledgers/rollup.md",
]
AMBIGUOUS_SOURCE_BASENAMES = {
    "main.md",
    "math_spine.md",
    "theorem_ledger.md",
    "v1.0_preprint.md",
    "v1.1_preprint.md",
    "v1.2_preprint.md",
    "v1.3_preprint.md",
}


@dataclass(frozen=True)
class EncEntry:
    path: Path
    rel: str
    frontmatter: dict[str, Any]
    body: str

    @property
    def enc_id(self) -> str:
        return str(self.frontmatter.get("id", ""))


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _sha256_file(path: Path) -> str:
    # Normalize CRLF -> LF before hashing for text files to avoid cross-platform churn.
    # The repo runs core.autocrlf=true with no `text eol=lf` rule for *.lean / *.md,
    # so those files are checked out CRLF on Windows and LF on Linux/CI.
    content = path.read_bytes()
    text_extensions = {".md", ".lean", ".json", ".yaml", ".yml", ".rs", ".txt"}
    if path.suffix.lower() in text_extensions:
        content = content.replace(b"\r\n", b"\n")
    return hashlib.sha256(content).hexdigest()


def _slug(value: str, limit: int = 80) -> str:
    slug = re.sub(r"[^A-Za-z0-9_.:-]+", "-", value.strip()).strip("-").lower()
    if not slug:
        slug = "anon"
    return slug[:limit]


def _json_dump(path: Path, data: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def _write_ndjson(path: Path, rows: list[dict[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    ordered = sorted(
        rows,
        key=lambda r: (
            str(r.get("type", r.get("@type", ""))),
            str(r.get("id", r.get("@id", ""))),
        ),
    )
    path.write_text(
        "".join(json.dumps(row, sort_keys=True) + "\n" for row in ordered),
        encoding="utf-8",
    )


def _strip_comment(value: str) -> str:
    in_q: str | None = None
    escaped = False
    for i, ch in enumerate(value):
        if escaped:
            escaped = False
            continue
        if ch == "\\":
            escaped = True
            continue
        if in_q:
            if ch == in_q:
                in_q = None
        elif ch in "\"'":
            in_q = ch
        elif ch == "#" and (i == 0 or value[i - 1] in " \t"):
            return value[:i].rstrip()
    return value


def _unquote(value: str) -> str:
    value = value.strip()
    if len(value) >= 2 and value[0] == value[-1] and value[0] in "\"'":
        return value[1:-1]
    return value


def _parse_inline_list(inner: str) -> list[str]:
    inner = inner.strip()
    if not inner:
        return []
    if '"' in inner or "'" in inner:
        return [
            m.group(1) or m.group(2)
            for m in re.finditer(r'"([^"]*)"|\'([^\']*)\'', inner)
        ]
    return [tok.strip() for tok in inner.split(",") if tok.strip()]


def parse_frontmatter(text: str) -> tuple[dict[str, Any], str]:
    lines = text.splitlines()
    if not lines or lines[0].strip() != "---":
        return {}, text
    fm: dict[str, Any] = {}
    i = 1
    current_list: str | None = None
    while i < len(lines):
        raw = lines[i]
        if raw.strip() == "---":
            i += 1
            break
        stripped = _strip_comment(raw)
        if not stripped.strip():
            i += 1
            continue
        item = re.match(r"^\s+-\s+(.*)$", stripped)
        if item and current_list:
            fm[current_list].append(_unquote(item.group(1)))
            i += 1
            continue
        kv = re.match(r"^([A-Za-z_][A-Za-z0-9_]*):\s*(.*)$", stripped)
        if not kv:
            i += 1
            continue
        key, value = kv.group(1), kv.group(2).strip()
        current_list = None
        if value == "":
            fm[key] = []
            current_list = key
        elif value.startswith("[") and value.endswith("]"):
            fm[key] = _parse_inline_list(value[1:-1])
        else:
            fm[key] = _unquote(value)
        i += 1
    for fld in ENTRY_LIST_FIELDS:
        if fld in fm and isinstance(fm[fld], str):
            fm[fld] = [fm[fld]] if fm[fld] else []
    return fm, "\n".join(lines[i:])


def section_content(body: str, heading: str) -> str:
    match = re.search(rf"(?m)^## {re.escape(heading)}\s*$", body)
    if not match:
        return ""
    rest = body[match.end() :]
    next_heading = re.search(r"(?m)^## ", rest)
    return (rest[: next_heading.start()] if next_heading else rest).strip()


def _source_path_from_ref(
    source_ref: str, aliases: dict[str, str] | None = None
) -> str:
    value = source_ref.strip().strip("`")
    if not value:
        return "UNKNOWN"
    backtick = re.match(r"^`([^`]+)`", value)
    if backtick:
        token = backtick.group(1)
    else:
        token = value
        ext = re.search(
            r"\.(?:md|lean|yaml|yml|json|ndjson|tex)\b", value, flags=re.IGNORECASE
        )
        if ext:
            token = value[: ext.end()]
        else:
            token = value.split()[0]
    source = _canonical_source(token)
    source = _lean_module_source_path(source) or source
    if aliases:
        return aliases.get(source, aliases.get(Path(source).name, source))
    return source


def _canonical_source(source: str) -> str:
    source = source.strip().strip("`").replace("\\", "/")
    for prefix in ("omega_engine/research/", "research/"):
        if source.startswith(prefix):
            return source[len(prefix) :]
    return source


def _lean_module_source_path(source: str) -> str | None:
    if re.search(
        r"\.(?:md|lean|yaml|yml|json|ndjson|tex)\b", source, flags=re.IGNORECASE
    ):
        return None
    parts = source.split(".")
    if len(parts) < 2:
        return None
    root = parts[0]
    if root == "OmegaCore":
        return f"omega_engine/lean4/OmegaCore/{parts[1]}.lean"
    if re.fullmatch(r"Paper\d{3}", root):
        return f"omega_engine/lean4/{root}/{parts[1]}.lean"
    return None


def _resolve_source_path(repo_root: Path, source: str) -> Path:
    source = _canonical_source(source)
    raw = Path(source)
    if raw.is_absolute():
        return raw
    direct = repo_root / raw
    if direct.exists():
        return direct
    research_relative = repo_root / "omega_engine" / "research" / raw
    if research_relative.exists():
        return research_relative
    return direct


def _manifest_rows(text: str) -> tuple[str, int, int, list[dict[str, str]]]:
    source = ""
    rows: list[dict[str, str]] = []
    total = 0
    undispositioned = 0
    for line in text.splitlines():
        if line.startswith("Source: `") and "`" in line[9:]:
            source = line.split("`", 2)[1]
        if line.startswith("Rows:"):
            nums = re.findall(r"\d+", line)
            if nums:
                total = int(nums[0])
            if len(nums) > 1:
                undispositioned = int(nums[1])
        if not (line.startswith("| `") and line.endswith("|")):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) != 8:
            continue
        rows.append(
            {
                "key": cells[0].strip("`"),
                "line": cells[1],
                "section": cells[2],
                "kind": cells[3],
                "label": cells[4],
                "name": cells[5],
                "status_tag": cells[6],
                "disposition": cells[7],
            }
        )
    return source, total, undispositioned, rows


class LibraryBuilder:
    def __init__(self, repo_root: Path):
        self.repo_root = repo_root.resolve()
        self.enc_dir = self.repo_root / "omega_engine" / "research" / "encyclopedia"
        self.entries_dir = self.enc_dir / "entries"
        self.library_dir = self.enc_dir / "library"
        self.objects: list[dict[str, Any]] = []
        self.morphisms: list[dict[str, Any]] = []
        self.obstructions: list[dict[str, Any]] = []
        self.certificates: dict[str, dict[str, Any]] = {}
        self.entries: list[EncEntry] = []
        self.source_aliases: dict[str, str] = {}

    def build(self) -> dict[str, Any]:
        self.entries = self._load_entries()
        self._emit_context()
        manifest_index = self._manifests_to_certificates()
        self._entries_to_graph()
        self._generated_views()
        self._statement_duplicate_obstructions()
        self._source_certificates(manifest_index)
        self._write_outputs()
        return self._summary()

    def _load_entries(self) -> list[EncEntry]:
        entries: list[EncEntry] = []
        for path in sorted(self.entries_dir.glob("*/*.md")):
            fm, body = parse_frontmatter(path.read_text(encoding="utf-8"))
            rel = path.relative_to(self.repo_root).as_posix()
            entries.append(EncEntry(path=path, rel=rel, frontmatter=fm, body=body))
        return entries

    def _emit_context(self) -> None:
        _json_dump(
            self.library_dir / "context.jsonld",
            {
                "@context": {
                    "enc": "https://omega-engine.local/finite-library#",
                    "id": "@id",
                    "type": "@type",
                    "source": {"@id": "enc:source"},
                    "target": {"@id": "enc:target"},
                    "predicate": {"@id": "enc:predicate"},
                }
            },
        )

    def _add_object(self, obj: dict[str, Any]) -> None:
        clean = {k: v for k, v in obj.items() if v not in ("", [], {}, None)}
        self.objects.append(clean)

    def _add_morphism(
        self, source: str, predicate: str, target: str, **extra: Any
    ) -> None:
        if not source or not target:
            return
        row = {
            "id": f"morphism:{_sha256_text(source + predicate + target)[:16]}",
            "type": "Morphism",
            "source": source,
            "predicate": predicate,
            "target": target,
        }
        row.update({k: v for k, v in extra.items() if v not in ("", [], {}, None)})
        self.morphisms.append(row)

    def _entries_to_graph(self) -> None:
        for ent in self.entries:
            fm = ent.frontmatter
            enc_id = ent.enc_id
            if not enc_id:
                continue
            entry_obj = f"enc:entry:{enc_id}"
            claim_obj = f"enc:claim:{enc_id}"
            statement = section_content(ent.body, "Statement")
            proof = section_content(ent.body, "Proof") or section_content(
                ent.body, "Proof Pointer"
            )
            provenance = section_content(ent.body, "Provenance")

            self._add_object(
                {
                    "id": entry_obj,
                    "type": "CatalogCard",
                    "enc_id": enc_id,
                    "kind": fm.get("kind", "UNKNOWN"),
                    "name": fm.get("name", enc_id),
                    "status": fm.get("status", "UNKNOWN"),
                    "lean_status": fm.get("lean_status", "UNKNOWN"),
                    "layer": fm.get("layer", "UNKNOWN"),
                    "entryPath": ent.rel,
                    "source": ent.rel,
                    "proofRef": f"enc:proof:{enc_id}" if proof else "",
                    "lean_refs": fm.get("lean_refs", []),
                    "extracted": fm.get("extracted", "UNKNOWN"),
                    "migration": fm.get("migration", "UNKNOWN"),
                }
            )
            self._add_object(
                {
                    "id": claim_obj,
                    "type": "Claim",
                    "enc_id": enc_id,
                    "kind": fm.get("kind", "UNKNOWN"),
                    "status": fm.get("status", "UNKNOWN"),
                    "source": ent.rel,
                    "statement_hash": _sha256_text(statement)
                    if statement
                    else "ABSENT",
                    "statement_status": "ABSENT" if not statement else "PRESENT",
                    "proofRef": f"enc:proof:{enc_id}" if proof else "",
                }
            )
            self._add_morphism(entry_obj, "states", claim_obj)

            if proof:
                proof_obj = f"enc:proof:{enc_id}"
                self._add_object(
                    {
                        "id": proof_obj,
                        "type": "ProofObject",
                        "enc_id": enc_id,
                        "source": ent.rel,
                        "proof_hash": _sha256_text(proof),
                    }
                )
                self._add_morphism(proof_obj, "proves", claim_obj)
                self._add_morphism(proof_obj, "proves", entry_obj)
            elif str(fm.get("status", "")) in PROVED_STATUSES:
                if not fm.get("lean_refs", []):
                    self.obstructions.append(
                        {
                            "id": f"obstruction:missing-proof:{enc_id}",
                            "type": "MissingMorphism",
                            "subject": f"hasProof:{claim_obj}",
                            "severity": "REPAIRABLE",
                            "resolved": False,
                            "proposal": f"lib:entry:{enc_id}:missing-proof-object",
                        }
                    )

            if provenance:
                prov_obj = f"enc:provenance:{enc_id}"
                self._add_object(
                    {
                        "id": prov_obj,
                        "type": "ProofObject",
                        "enc_id": enc_id,
                        "source": ent.rel,
                        "provenance_hash": _sha256_text(provenance),
                    }
                )
                self._add_morphism(prov_obj, "provenance", entry_obj)

            for dep in fm.get("uses", []):
                self._add_morphism(entry_obj, "uses", f"enc:entry:{dep}")

            for alias in fm.get("aliases", []):
                alias_obj = f"enc:alias:{_slug(alias)}"
                self._add_object(
                    {
                        "id": alias_obj,
                        "type": "Alias",
                        "value": alias,
                        "source": ent.rel,
                    }
                )
                self._add_morphism(alias_obj, "aliases", entry_obj)

            for lean_ref in fm.get("lean_refs", []):
                lean_obj = f"enc:lean:{_slug(enc_id + '-' + lean_ref)}"
                self._add_object(
                    {
                        "id": lean_obj,
                        "type": "LeanTarget",
                        "ref": lean_ref,
                        "source": ent.rel,
                    }
                )
                self._add_morphism(claim_obj, "mechanized_by", lean_obj)
                self._add_morphism(entry_obj, "mechanized_by", lean_obj)

            for source_ref in fm.get("sources", []):
                source_path = _source_path_from_ref(
                    str(source_ref), self.source_aliases
                )
                span_id = f"enc:span:{_sha256_text(enc_id + str(source_ref))[:16]}"
                self._add_object(
                    {
                        "id": span_id,
                        "type": "SourceSpan",
                        "sourceFile": source_path,
                        "selector": source_ref,
                        "resolution": "POINTER_ONLY",
                        "disposition": "extracts_to",
                    }
                )
                self._add_morphism(span_id, "extracts_to", entry_obj)
                self._certificate_for_source(source_path).setdefault(
                    "entry_refs", []
                ).append(enc_id)

    def _generated_views(self) -> None:
        entry_ids = {e.enc_id for e in self.entries if e.enc_id}
        for rel in GENERATED_VIEWS:
            path = self.enc_dir / rel
            if not path.exists() or not path.is_file():
                continue
            view_id = f"enc:view:{_slug(rel)}"
            self._add_object(
                {
                    "id": view_id,
                    "type": "GeneratedView",
                    "sourceFile": f"omega_engine/research/encyclopedia/{rel}",
                    "source": f"omega_engine/research/encyclopedia/{rel}",
                    "sha256": _sha256_file(path),
                }
            )
            if rel == "registry.md":
                text = path.read_text(encoding="utf-8")
                view_ids = set(re.findall(r"\bENC-\d{4}\b", text))
                missing = sorted(entry_ids - view_ids)
                extra = sorted(view_ids - entry_ids)
                if missing or extra:
                    self.obstructions.append(
                        {
                            "id": "obstruction:generated-view:registry",
                            "type": "GeneratedViewDrift",
                            "subject": view_id,
                            "severity": "BLOCKED",
                            "resolved": False,
                            "missing": missing,
                            "extra": extra,
                        }
                    )

    def _manifests_to_certificates(self) -> dict[str, dict[str, Any]]:
        manifest_index: dict[str, dict[str, Any]] = {}
        alias_candidates: dict[str, set[str]] = defaultdict(set)
        for manifest in sorted((self.enc_dir / "manifests").glob("*.md")):
            source, rows, undispositioned, manifest_rows = _manifest_rows(
                manifest.read_text(encoding="utf-8")
            )
            source = _canonical_source(source)
            if not source:
                continue
            for alias in {source, Path(source).name}:
                if alias:
                    if (
                        alias == Path(source).name
                        and source != alias
                        and alias.lower() in AMBIGUOUS_SOURCE_BASENAMES
                    ):
                        continue
                    alias_candidates[alias].add(source)
            cert = self._certificate_for_source(source)
            cert["manifest"] = manifest.relative_to(self.repo_root).as_posix()
            cert["manifest_rows"] = rows
            cert["undispositioned_claims"] = undispositioned
            cert["manifest_dispositions"] = len(manifest_rows)
            manifest_index[source] = cert
            for row in manifest_rows:
                if row["disposition"] in {"-", "—", ""}:
                    self.obstructions.append(
                        {
                            "id": f"obstruction:undispositioned:{_sha256_text(source + row['key'])[:16]}",
                            "type": "UndispositionedSpan",
                            "subject": source,
                            "severity": "REPAIRABLE",
                            "resolved": False,
                            "proposal": f"lib:source:{_slug(source)}:unmapped-span",
                        }
                    )
        self.source_aliases = {
            alias: next(iter(sources))
            for alias, sources in alias_candidates.items()
            if len(sources) == 1
        }
        return manifest_index

    def _source_certificates(self, manifest_index: dict[str, dict[str, Any]]) -> None:
        entry_ids = {e.enc_id for e in self.entries if e.enc_id}
        for source, cert in self.certificates.items():
            path = _resolve_source_path(self.repo_root, source)
            cert["source_exists"] = path.exists()
            cert["source_sha256"] = (
                _sha256_file(path) if path.exists() and path.is_file() else "ABSENT"
            )
            cert["entry_refs"] = sorted(set(cert.get("entry_refs", [])))
            cert.setdefault("manifest", "ABSENT")
            cert.setdefault("manifest_rows", 0)
            cert.setdefault("undispositioned_claims", 0)
            cert.setdefault("missing_entries", 0)
            cert.setdefault("duplicate_claim_conflicts", 0)
            if cert["manifest"] != "ABSENT":
                manifest_path = self.repo_root / cert["manifest"]
                _, _, _, manifest_rows = _manifest_rows(
                    manifest_path.read_text(encoding="utf-8")
                )
                missing = []
                for row in manifest_rows:
                    disp = row["disposition"]
                    if disp.startswith("ENC-") and disp not in entry_ids:
                        missing.append(disp)
                cert["missing_entries"] = len(missing)
                if missing:
                    cert["missing_entry_ids"] = sorted(missing)
            archive_blockers = []
            if not cert["source_exists"]:
                archive_blockers.append("missing_source")
            if cert["manifest"] == "ABSENT":
                archive_blockers.append("missing_manifest")
            elif cert["manifest_rows"] <= 0:
                archive_blockers.append("empty_manifest")
            if cert["undispositioned_claims"] != 0:
                archive_blockers.append("undispositioned_claims")
            if cert["missing_entries"] != 0:
                archive_blockers.append("missing_entries")
            if cert["duplicate_claim_conflicts"] != 0:
                archive_blockers.append("duplicate_claim_conflicts")
            cert["archive_blockers"] = archive_blockers
            cert["safe_to_archive"] = not archive_blockers
            if not cert["safe_to_archive"]:
                self.obstructions.append(
                    {
                        "id": f"obstruction:archive:{_sha256_text(source)[:16]}",
                        "type": "ArchiveBlocked",
                        "subject": source,
                        "severity": "REPAIRABLE",
                        "evidence": "archive blockers: " + ", ".join(archive_blockers),
                        "archive_blockers": archive_blockers,
                        "resolved": False,
                        "proposal": f"lib:archive:{_slug(source)}:blocked",
                    }
                )

    def _certificate_for_source(self, source: str) -> dict[str, Any]:
        source = _canonical_source(source)
        if not source:
            source = "UNKNOWN"
        if source not in self.certificates:
            self.certificates[source] = {"source": source, "entry_refs": []}
        return self.certificates[source]

    def _statement_duplicate_obstructions(self) -> None:
        by_hash: dict[str, list[str]] = defaultdict(list)
        for obj in self.objects:
            if obj.get("type") == "Claim" and obj.get("statement_hash") not in {
                "",
                "ABSENT",
                None,
            }:
                by_hash[str(obj["statement_hash"])].append(str(obj["id"]))
        for statement_hash, ids in sorted(by_hash.items()):
            if len(ids) < 2:
                continue
            self.obstructions.append(
                {
                    "id": f"obstruction:duplicate:{statement_hash[:16]}",
                    "type": "DuplicateWithoutWitness",
                    "subject": statement_hash,
                    "severity": "BLOCKED",
                    "resolved": False,
                    "claim_ids": sorted(ids),
                    "proposal": f"lib:dup:{statement_hash}:needs-identity-witness",
                }
            )
            claim_enc_ids = {cid.split(":")[-1] for cid in ids}
            for cert in self.certificates.values():
                if any(
                    enc_id in claim_enc_ids for enc_id in cert.get("entry_refs", [])
                ):
                    cert["duplicate_claim_conflicts"] = (
                        int(cert.get("duplicate_claim_conflicts", 0)) + 1
                    )

    def _write_outputs(self) -> None:
        self.library_dir.mkdir(parents=True, exist_ok=True)
        _write_ndjson(self.library_dir / "objects.ndjson", self.objects)
        _write_ndjson(self.library_dir / "morphisms.ndjson", self.morphisms)
        _write_ndjson(self.library_dir / "obstructions.ndjson", self.obstructions)
        cert_dir = self.library_dir / "certificates"
        cert_dir.mkdir(parents=True, exist_ok=True)
        for old in cert_dir.glob("*.json"):
            old.unlink()
        for source, cert in sorted(self.certificates.items()):
            _json_dump(cert_dir / f"{_slug(source, 96)}.json", cert)
        self._write_report()

    def _write_report(self) -> None:
        summary = self._summary()
        lines = [
            "# Finite Library report",
            "",
            "> GENERATED by `python .claude/skills/panepistimion-math-prof/finite_library/cli.py build`.",
            "> Do not hand-edit; rebuild from ENC sources.",
            "",
            "## Summary",
            "",
            f"- entries: {summary['entries']}",
            f"- objects: {summary['objects']}",
            f"- morphisms: {summary['morphisms']}",
            f"- obstructions: {summary['obstructions']}",
            f"- source certificates: {summary['certificates']}",
            f"- archive-safe sources: {summary['archive_safe_sources']}",
            "",
            "## Obstruction Types",
            "",
        ]
        for key, value in sorted(summary["obstruction_types"].items()):
            lines.append(f"- {key}: {value}")
        lines += [
            "",
            "## Archive Blockers",
            "",
        ]
        archive_blockers = summary.get("archive_blockers", {})
        if archive_blockers:
            for key, value in sorted(archive_blockers.items()):
                lines.append(f"- {key}: {value}")
        else:
            lines.append("- none")
        lines += [
            "",
            "## Commands",
            "",
            "```text",
            "python .claude/skills/panepistimion-math-prof/finite_library/cli.py build",
            "python .claude/skills/panepistimion-math-prof/finite_library/cli.py check",
            "python .claude/skills/lib-encyclopedia-librarian/scripts/encyclopedia_audit.py --library-root omega_engine/research/encyclopedia/library",
            "```",
            "",
        ]
        report = self.library_dir / "reports" / "finite_library_report.md"
        report.parent.mkdir(parents=True, exist_ok=True)
        report.write_text("\n".join(lines), encoding="utf-8")

    def _summary(self) -> dict[str, Any]:
        obstruction_types: dict[str, int] = defaultdict(int)
        archive_blockers: dict[str, int] = defaultdict(int)
        for obs in self.obstructions:
            obstruction_types[str(obs.get("type", "UNKNOWN"))] += 1
        for cert in self.certificates.values():
            for blocker in cert.get("archive_blockers", []):
                archive_blockers[str(blocker)] += 1
        return {
            "entries": len(self.entries),
            "objects": len(self.objects),
            "morphisms": len(self.morphisms),
            "obstructions": len(self.obstructions),
            "certificates": len(self.certificates),
            "archive_safe_sources": sum(
                1
                for cert in self.certificates.values()
                if cert.get("safe_to_archive") is True
            ),
            "obstruction_types": dict(obstruction_types),
            "archive_blockers": dict(archive_blockers),
        }


def build_library(repo_root: Path) -> dict[str, Any]:
    return LibraryBuilder(repo_root).build()


def load_missing(library_root: Path) -> list[dict[str, Any]]:
    rows = []
    path = library_root / "obstructions.ndjson"
    if not path.exists():
        return rows
    for raw in path.read_text(encoding="utf-8").splitlines():
        if raw.strip():
            rows.append(json.loads(raw))
    return rows
