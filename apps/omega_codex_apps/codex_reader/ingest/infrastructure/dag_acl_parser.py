"""Anti-Corruption Layer parsers for dag/derivation_dag.json, codex_spine.json, and all 24 atlas/ files."""

from __future__ import annotations

from collections import defaultdict
import csv
import hashlib
import io
import json
from pathlib import PurePosixPath
import re
from typing import Any, Container

import yaml

from ..domain.entities import (
    AtlasPassageRecord,
    AtlasSectionRecord,
    ChangelogEntryRecord,
    ClaimMapLinkRecord,
    ClaimRecord,
    EdgeRecord,
    EvidenceRecord,
    OpenObligationRecord,
    ProvenanceEntryRecord,
    ReadingStepRecord,
    RungMicroStepRecord,
    RungRecord,
    TermRecord,
    TfqmRecord,
    TrackedFileRecord,
    WallAssetRecord,
)
from ..domain.errors import ErrorCode, ReaderIngestError
from ..domain.ports import GitTreeEntry
from ..domain.result import Err, Ok, Result
from ..domain.services import (
    extract_referenced_claim_ids,
    normalize_evidence_reference,
)
from ..domain.value_objects import (
    classify_obligation_status,
    classify_place_group,
    content_type_for_path,
    is_deductive_edge_kind,
)

# All 15 artifact keys observed in dag/derivation_dag.json mapped to normalized evidence roles
ARTIFACT_ROLE_MAP: dict[str, tuple[str, bool]] = {
    "lean_file": ("lean_file", True),
    "lean_files": ("lean_file", True),
    "lean_module": ("lean_module", False),
    "lean_theorems": ("lean_theorem", False),
    "receipt_json": ("receipt_json", True),
    "rust_checks": ("rust_check", True),
    "rust_modules": ("rust_module", True),
    "rust_receipt_json": ("rust_receipt_json", True),
    "rust_adapters": ("rust_adapter", True),
    "rust_diagnostics": ("rust_diagnostic", True),
    "rust_correspondence": ("rust_correspondence", False),
    "receipt_checker_after_registration": ("receipt_checker_after_registration", True),
    "legacy_audit_scripts": ("legacy_audit_script", True),
    "agda_files": ("agda_file", True),
    "doc_refs": ("doc_ref", True),
}

_WALL_CATALOG: tuple[tuple[str, str, str | None, str], ...] = (
    ("overview_svg", "Reconstruction Wall Overview (SVG)", None, "reconstruction_wall.svg"),
    ("overview_pdf", "Reconstruction Wall Overview (36x24 PDF)", None, "reconstruction_wall.pdf"),
    ("map_svg", "Full Reconstruction Map (SVG)", None, "reconstruction_map.svg"),
    ("succession_svg", "Rung R3 · Succession Wall (SVG)", "R3", "reconstruction_succession_wall.svg"),
    ("succession_pdf", "Rung R3 · Succession Wall (PDF)", "R3", "reconstruction_succession_wall.pdf"),
    ("information_svg", "Rung R4 · Information Wall (SVG)", "R4", "reconstruction_information_wall.svg"),
    ("information_pdf", "Rung R4 · Information Wall (PDF)", "R4", "reconstruction_information_wall.pdf"),
)

# Homes of the Atlas files, newest first, so that an earlier revision can still be read.
_ATLAS_HOMES: tuple[str, ...] = (
    "atlas/000-ATLAS-DAG",
    "atlas/documentation/claims_and_dag",
    "atlas/documentation",
    "atlas",
)


def atlas_home(paths: Container[str]) -> str:
    """Return the newest Atlas home in a tree listing; a home is recognised by `atlas.md`."""
    return next((home for home in _ATLAS_HOMES if f"{home}/atlas.md" in paths), "atlas")


_RUNG_MICRO_TSVS: tuple[tuple[str, str], ...] = (
    ("R1", "reconstruction_floor.tsv"),
    ("R2", "reconstruction_distinction.tsv"),
    ("R3", "reconstruction_succession.tsv"),
    ("R4", "reconstruction_information.tsv"),
)

_HEADING_RE = re.compile(r"^(#{1,4})\s+(.+?)\s*$")


def _slugify(text: str) -> str:
    slug = re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")
    return slug or "section"


def _iter_strings(value: Any) -> list[str]:
    if value is None:
        return []
    if isinstance(value, str):
        return [value] if value.strip() else []
    if isinstance(value, list):
        out: list[str] = []
        for item in value:
            out.extend(_iter_strings(item))
        return out
    if isinstance(value, dict):
        out = []
        for item in value.values():
            out.extend(_iter_strings(item))
        return out
    return [str(value)]


def _file_kind_for_dag_path(path: PurePosixPath) -> str:
    if "evidence" in path.parts or "lean_receipts" in path.parts:
        return "Evidence and data"
    if path.suffix.lower() == ".md":
        return "Markdown"
    if path.suffix.lower() in {
        ".json",
        ".jsonl",
        ".tsv",
        ".csv",
        ".txt",
        ".log",
        ".out",
        ".png",
        ".svg",
        ".pdf",
        ".npz",
    }:
        return "Evidence and data"
    return "Source and other files"


def parse_spine(
    spine_bytes: bytes,
) -> Result[tuple[tuple[RungRecord, ...], dict[str, str]], ReaderIngestError]:
    try:
        spine = json.loads(spine_bytes.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        return Err(
            ReaderIngestError(
                code=ErrorCode.MALFORMED_SOURCE_DATA,
                message=f"Malformed codex_spine.json: {exc}",
            )
        )
    rungs: list[RungRecord] = []
    for idx, item in enumerate(spine.get("rungs", []), start=1):
        rungs.append(
            RungRecord(
                rung_key=str(item.get("key", f"R{idx}")),
                rung_order=idx,
                name=str(item.get("name", "")),
                about=str(item.get("about", "")),
                exit_test=str(item.get("exit_test", "")),
                status=str(item.get("status", "")),
                forced_summary=str(item.get("forced", "")),
                admitted_summary=str(item.get("admitted", "")),
                missing_summary=str(item.get("missing", "")),
            )
        )
    assignments = {
        str(k): str(v) for k, v in (spine.get("assignments") or {}).items()
    }
    return Ok((tuple(rungs), assignments))


def parse_dag(
    dag_bytes: bytes,
    all_tree_entries: dict[str, GitTreeEntry],
    spine_assignments: dict[str, str],
) -> Result[
    tuple[
        tuple[TermRecord, ...],
        tuple[ClaimRecord, ...],
        tuple[EdgeRecord, ...],
        tuple[EvidenceRecord, ...],
    ],
    ReaderIngestError,
]:
    try:
        dag = json.loads(dag_bytes.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        return Err(
            ReaderIngestError(
                code=ErrorCode.MALFORMED_SOURCE_DATA,
                message=f"Malformed derivation_dag.json: {exc}",
            )
        )

    terms: list[TermRecord] = []
    raw_terms = dag.get("terms_catalog") or {}
    if isinstance(raw_terms, dict):
        for term_name, supplier_id in sorted(raw_terms.items()):
            terms.append(
                TermRecord(
                    term_name=str(term_name),
                    supplier_claim_id=str(supplier_id),
                )
            )

    claims: list[ClaimRecord] = []
    evidence: list[EvidenceRecord] = []
    seen_ids: set[str] = set()
    ev_ord = 0

    for node in dag.get("nodes", []):
        cid = str(node.get("id", "")).strip()
        if not cid or cid in seen_ids:
            return Err(
                ReaderIngestError(
                    code=ErrorCode.MALFORMED_SOURCE_DATA,
                    message=f"Missing or duplicate DAG node id: {cid!r}",
                )
            )
        seen_ids.add(cid)

        bucket = str(node.get("bucket", ""))
        status_detail = str(node.get("status_detail", ""))
        classification = classify_obligation_status(bucket, status_detail)
        statement = str(node.get("statement", ""))
        place = spine_assignments.get(cid, "Unplaced")

        extra_meta: dict[str, object] = {}
        for meta_key in (
            "stage",
            "claim_type",
            "uuid",
            "price_evidence",
            "claim_alignment",
            "evidence_class",
            "discrepancy_record",
            "related_results",
            "research_map_refs",
        ):
            val = node.get(meta_key)
            if val not in (None, [], {}):
                extra_meta[meta_key] = val

        claims.append(
            ClaimRecord(
                id=cid,
                code=str(node.get("code", "")),
                title=str(node.get("title", "")),
                statement=statement,
                bucket=bucket,
                status_detail=status_detail,
                status_category=classification.category,
                is_open_obligation=classification.is_open_obligation,
                layer=str(node.get("layer", "")),
                place=place,
                holds_on=tuple(str(t) for t in (node.get("holds_on") or [])),
                defines_terms=tuple(str(t) for t in (node.get("defines_terms") or [])),
                statement_sha256=hashlib.sha256(statement.encode("utf-8")).hexdigest(),
                metadata=extra_meta,
            )
        )

        artifacts = node.get("artifacts") or {}
        for raw_key, raw_value in artifacts.items():
            role, expects_path = ARTIFACT_ROLE_MAP.get(
                raw_key, (str(raw_key), True)
            )
            for item in _iter_strings(raw_value):
                ev_ord += 1
                if expects_path:
                    norm = normalize_evidence_reference(item)
                    exists = (
                        norm.resolved_path in all_tree_entries
                        if norm.resolved_path is not None
                        else False
                    )
                    symbol = norm.fragment if role in ("rust_diagnostic", "rust_check") else None
                    evidence.append(
                        EvidenceRecord(
                            ordinal=ev_ord,
                            claim_id=cid,
                            role=role,
                            raw_ref=item,
                            resolved_path=norm.resolved_path,
                            fragment=norm.fragment,
                            symbol=symbol,
                            annotation=norm.annotation,
                            path_exists=exists,
                        )
                    )
                else:
                    evidence.append(
                        EvidenceRecord(
                            ordinal=ev_ord,
                            claim_id=cid,
                            role=role,
                            raw_ref=item,
                            resolved_path=None,
                            fragment=None,
                            symbol=item if role in ("lean_module", "lean_theorem") else None,
                            annotation=item if role == "rust_correspondence" else None,
                            path_exists=False,
                        )
                    )

        # Preserve top-level legacy fields present on 173 nodes without duplicating artifact entries
        for top_key, role in (
            ("lean_module", "lean_module"),
            ("lean_theorems", "lean_theorem"),
            ("rust_module", "rust_module"),
        ):
            if top_key in node and top_key not in artifacts:
                for item in _iter_strings(node.get(top_key)):
                    ev_ord += 1
                    norm = normalize_evidence_reference(item)
                    evidence.append(
                        EvidenceRecord(
                            ordinal=ev_ord,
                            claim_id=cid,
                            role=role,
                            raw_ref=item,
                            resolved_path=norm.resolved_path,
                            fragment=norm.fragment,
                            symbol=item if norm.resolved_path is None else norm.fragment,
                            annotation=norm.annotation,
                            path_exists=(
                                norm.resolved_path in all_tree_entries
                                if norm.resolved_path
                                else False
                            ),
                        )
                    )

    edges: list[EdgeRecord] = []
    for idx, raw_edge in enumerate(dag.get("edges", []), start=1):
        frm = str(raw_edge.get("from", ""))
        to = str(raw_edge.get("to", ""))
        if frm not in seen_ids or to not in seen_ids:
            continue
        kind = str(raw_edge.get("kind", "derives"))
        edges.append(
            EdgeRecord(
                ordinal=idx,
                from_id=frm,
                to_id=to,
                kind=kind,
                is_deductive=is_deductive_edge_kind(kind),
                note=str(raw_edge.get("note", "")),
            )
        )

    return Ok((tuple(terms), tuple(claims), tuple(edges), tuple(evidence)))


def build_tracked_dag_files(
    dag_entries: dict[str, GitTreeEntry],
    evidence: tuple[EvidenceRecord, ...],
    layout_tsv_bytes: bytes | None,
) -> tuple[TrackedFileRecord, ...]:
    copies: dict[str, list[str]] = defaultdict(list)
    for path, entry in dag_entries.items():
        copies[entry.git_blob].append(path)

    preferred = {
        oid: min(
            paths,
            key=lambda p: (p.startswith("dag/derivations/tfqm/"), p.count("/"), p),
        )
        for oid, paths in copies.items()
    }

    owners: dict[str, set[str]] = defaultdict(set)
    for ev in evidence:
        if ev.resolved_path and ev.resolved_path in dag_entries:
            owners[ev.resolved_path].add(ev.claim_id)

    previous_map: dict[str, list[str]] = defaultdict(list)
    if layout_tsv_bytes:
        text = layout_tsv_bytes.decode("utf-8", errors="replace")
        for row in csv.DictReader(io.StringIO(text), delimiter="\t"):
            curr = row.get("current_path", "")
            prev = row.get("previous_path", "")
            if curr and prev and curr in dag_entries:
                previous_map[curr].append(prev)

    records: list[TrackedFileRecord] = []
    for path, entry in sorted(dag_entries.items()):
        posix = PurePosixPath(path)
        topic = (
            posix.parts[2]
            if len(posix.parts) > 3 and posix.parts[1] == "derivations"
            else "DAG registers"
        )
        records.append(
            TrackedFileRecord(
                path=path,
                git_mode=entry.git_mode,
                git_blob=entry.git_blob,
                bytes=entry.byte_size,
                topic=topic,
                kind=_file_kind_for_dag_path(posix),
                preferred_path=preferred[entry.git_blob],
                same_blob_paths=len(copies[entry.git_blob]),
                owner_ids=tuple(sorted(owners[path])),
                previous_paths=tuple(previous_map[path]),
            )
        )
    return tuple(records)


def _safe_json_list(raw: str) -> list[Any]:
    if not raw or not raw.strip():
        return []
    try:
        parsed = json.loads(raw)
        return parsed if isinstance(parsed, list) else []
    except json.JSONDecodeError:
        return []


def parse_reading_steps_tsv(raw_bytes: bytes) -> tuple[ReadingStepRecord, ...]:
    text = raw_bytes.decode("utf-8", errors="replace")
    steps: list[ReadingStepRecord] = []
    for row in csv.DictReader(io.StringIO(text), delimiter="\t"):
        priced_raw = _safe_json_list(row.get("priced_intermediate_steps", ""))
        priced = tuple(
            {
                "step": str(item.get("step", "")),
                "price": str(item.get("price", "")),
            }
            for item in priced_raw
            if isinstance(item, dict)
        )
        direct_terms = tuple(
            (str(pair[0]), str(pair[1]))
            for pair in _safe_json_list(row.get("direct_terms_and_suppliers", ""))
            if isinstance(pair, list) and len(pair) >= 2
        )
        inherited_terms = tuple(
            (str(pair[0]), str(pair[1]))
            for pair in _safe_json_list(row.get("inherited_terms_and_suppliers", ""))
            if isinstance(pair, list) and len(pair) >= 2
        )
        steps.append(
            ReadingStepRecord(
                rung=str(row.get("rung", "")),
                step_in_rung=int(row.get("step_in_rung", "0") or "0"),
                dag_id=str(row.get("dag_id", "")),
                caption=str(row.get("caption", "")),
                price_or_result_on_terms=str(row.get("price_or_result_on_terms", "")),
                rung_section=str(row.get("rung_section", "")),
                open_obligations_in_closure=tuple(
                    str(x)
                    for x in _safe_json_list(
                        row.get("open_obligations_in_input_closure", "")
                    )
                ),
                input_closure_dag_ids=tuple(
                    str(x)
                    for x in _safe_json_list(row.get("input_closure_dag_ids", ""))
                ),
                priced_intermediate_steps=priced,
                direct_terms_and_suppliers=direct_terms,
                inherited_terms_and_suppliers=inherited_terms,
                ledger_gap=str(row.get("ledger_gap", "")),
                remaining_obligation=str(row.get("remaining_obligation", "")),
            )
        )
    return tuple(steps)


def parse_rung_micro_steps(
    rung: str, raw_bytes: bytes
) -> tuple[RungMicroStepRecord, ...]:
    text = raw_bytes.decode("utf-8", errors="replace")
    out: list[RungMicroStepRecord] = []
    for idx, row in enumerate(csv.DictReader(io.StringIO(text), delimiter="\t"), start=1):
        out.append(
            RungMicroStepRecord(
                rung=rung,
                row_ordinal=idx,
                section=str(row.get("section", "")),
                dag_id=str(row.get("dag_id", "")),
                step_in_record=int(row.get("step_in_record", "0") or "0"),
                step_label=str(row.get("step", "")),
                price=str(row.get("price", "")),
                direct_terms=str(row.get("direct_terms", "")),
                dag_status=str(row.get("dag_status", "")),
            )
        )
    return tuple(out)


def build_open_obligations(
    claims: tuple[ClaimRecord, ...],
    evidence: tuple[EvidenceRecord, ...],
    open_tsv_bytes: bytes | None,
) -> tuple[OpenObligationRecord, ...]:
    """Combine atlas/reconstruction_open.tsv with ALL non-discharged OWED DAG nodes."""
    tsv_rows: dict[str, dict[str, str]] = {}
    if open_tsv_bytes:
        text = open_tsv_bytes.decode("utf-8", errors="replace")
        for row in csv.DictReader(io.StringIO(text), delimiter="\t"):
            did = str(row.get("dag_id", "")).strip()
            if did:
                tsv_rows[did] = row

    docs_by_claim: dict[str, list[str]] = defaultdict(list)
    for ev in evidence:
        if ev.resolved_path and ev.role == "doc_ref":
            docs_by_claim[ev.claim_id].append(ev.resolved_path)

    records: list[OpenObligationRecord] = []
    for claim in claims:
        if not claim.is_open_obligation:
            continue
        tsv = tsv_rows.get(claim.id)
        place = (tsv.get("place") if tsv else None) or claim.place or "Unplaced"
        sources: list[str] = []
        if tsv and tsv.get("source_documents"):
            raw_docs = tsv["source_documents"].strip()
            parsed = _safe_json_list(raw_docs)
            if parsed:
                sources = [str(x) for x in parsed]
            else:
                sources = [s.strip() for s in raw_docs.split(";") if s.strip()]
        if not sources:
            sources = docs_by_claim.get(claim.id, [])
        records.append(
            OpenObligationRecord(
                dag_id=claim.id,
                place=place,
                place_group=classify_place_group(place),
                dag_status=claim.status_detail,
                status_category=claim.status_category,
                title=claim.title,
                statement=claim.statement,
                source_documents=tuple(dict.fromkeys(sources)),
                local_followup=str(tsv.get("local_followup", "")) if tsv else "",
            )
        )

    group_order = {"SPINE_RUNG": 0, "BAND": 1, "INTAKE": 2, "UNPLACED": 3}
    records.sort(key=lambda r: (group_order.get(r.place_group.value, 9), r.place, r.dag_id))
    return tuple(records)


def parse_claim_map_yaml(
    raw_bytes: bytes,
) -> tuple[str | None, tuple[ClaimMapLinkRecord, ...], tuple[AtlasPassageRecord, ...]]:
    data = yaml.safe_load(raw_bytes.decode("utf-8", errors="replace")) or {}
    revision = str(data.get("revision")) if data.get("revision") else None

    passages: list[AtlasPassageRecord] = []
    raw_passages = data.get("atlas_passages") or {}
    if isinstance(raw_passages, dict):
        for line_key, body in raw_passages.items():
            try:
                line_num = int(line_key)
            except (TypeError, ValueError):
                continue
            if isinstance(body, dict):
                heading = str(body.get("heading", ""))
                text = str(body.get("text", body.get("body", "")))
            else:
                heading = ""
                text = str(body)
            passages.append(
                AtlasPassageRecord(source_line=line_num, heading=heading, body=text)
            )
    passages.sort(key=lambda p: p.source_line)

    claim_index: dict[str, dict[str, Any]] = {}
    for row in data.get("claims") or []:
        cid = str(row.get("claim_id", ""))
        if cid:
            claim_index[cid] = row

    links: list[ClaimMapLinkRecord] = []
    ord_num = 0
    for dag_id, groups in (data.get("dag_to_ledger") or {}).items():
        if not isinstance(groups, dict):
            continue
        for strength in ("primary", "claim_specific", "context"):
            for ledger_id in groups.get(strength) or []:
                ord_num += 1
                meta = claim_index.get(str(ledger_id), {})
                prose_lines_raw = meta.get("atlas_prose") or []
                prose_lines = tuple(
                    int(x) for x in prose_lines_raw if isinstance(x, int)
                )
                links.append(
                    ClaimMapLinkRecord(
                        ordinal=ord_num,
                        dag_id=str(dag_id),
                        ledger_claim_id=str(ledger_id),
                        link_strength=strength,
                        ledger_status=str(meta.get("ledger_status", "")),
                        ledger_lines=str(meta.get("ledger_lines", "")),
                        has_atlas_prose=bool(prose_lines),
                        atlas_prose_lines=prose_lines,
                    )
                )
    return revision, tuple(links), tuple(passages)


def parse_atlas_markdown_sections(raw_bytes: bytes) -> tuple[AtlasSectionRecord, ...]:
    lines = raw_bytes.decode("utf-8", errors="replace").splitlines()
    sections: list[AtlasSectionRecord] = []
    current_level = 1
    current_heading = "Omega Codex Atlas"
    current_start = 1
    buf: list[str] = []

    def flush(end_line: int) -> None:
        body = "\n".join(buf).strip()
        if not body and sections:
            return
        sections.append(
            AtlasSectionRecord(
                ordinal=len(sections) + 1,
                level=current_level,
                anchor=_slugify(current_heading),
                heading=current_heading,
                line_start=current_start,
                line_end=max(current_start, end_line),
                body=body,
                referenced_ids=extract_referenced_claim_ids(current_heading + "\n" + body),
            )
        )

    for line_no, line in enumerate(lines, start=1):
        match = _HEADING_RE.match(line)
        if match and len(match.group(1)) <= 2:
            flush(line_no - 1)
            current_level = len(match.group(1))
            current_heading = match.group(2).strip()
            current_start = line_no
            buf = []
        else:
            buf.append(line)
    flush(len(lines))
    return tuple(sections)


def parse_changelog_markdown(raw_bytes: bytes) -> tuple[ChangelogEntryRecord, ...]:
    lines = raw_bytes.decode("utf-8", errors="replace").splitlines()
    entries: list[ChangelogEntryRecord] = []
    heading: str | None = None
    start_line = 1
    buf: list[str] = []

    def flush() -> None:
        if heading is None:
            return
        body = "\n".join(buf).strip()
        entries.append(
            ChangelogEntryRecord(
                ordinal=len(entries) + 1,
                heading=heading,
                line_start=start_line,
                body=body,
                referenced_ids=extract_referenced_claim_ids(heading + "\n" + body),
            )
        )

    for line_no, line in enumerate(lines, start=1):
        if line.startswith("## "):
            flush()
            heading = line[3:].strip()
            start_line = line_no
            buf = []
        elif heading is not None:
            buf.append(line)
    flush()
    return tuple(entries)


def parse_provenance_json(raw_bytes: bytes) -> tuple[ProvenanceEntryRecord, ...]:
    data = json.loads(raw_bytes.decode("utf-8", errors="replace"))
    entries: list[ProvenanceEntryRecord] = []
    ord_num = 0
    for key, category in (("files", "imported"), ("restored_sources", "restored")):
        raw_list = data.get(key)
        if not isinstance(raw_list, list):
            continue
        for item in raw_list:
            if not isinstance(item, dict):
                continue
            ord_num += 1
            entries.append(
                ProvenanceEntryRecord(
                    ordinal=ord_num,
                    current_path=str(
                        item.get("current_path")
                        or item.get("destination_path")
                        or item.get("path")
                        or ""
                    ),
                    source_path=str(item.get("source_path", "")),
                    sha256=str(item.get("sha256", item.get("original_sha256", ""))),
                    size_bytes=int(item.get("bytes", item.get("size", 0)) or 0),
                    edited_after_copy=bool(item.get("edited_after_copy", False)),
                    category=category,
                )
            )
    return tuple(entries)


def parse_tfqm_tsv(raw_bytes: bytes) -> tuple[TfqmRecord, ...]:
    text = raw_bytes.decode("utf-8", errors="replace")
    out: list[TfqmRecord] = []
    for idx, row in enumerate(csv.DictReader(io.StringIO(text), delimiter="\t"), start=1):
        inputs = tuple(
            s.strip()
            for s in str(row.get("joint_inputs", "")).replace(";", ",").split(",")
            if s.strip()
        )
        summary = ""
        raw_rec = row.get("full_source_record", "")
        if raw_rec:
            try:
                parsed = json.loads(raw_rec)
                if isinstance(parsed, dict):
                    summary = str(
                        parsed.get("statement")
                        or parsed.get("title")
                        or parsed.get("note")
                        or ""
                    )[:400]
            except json.JSONDecodeError:
                summary = raw_rec[:300]
        out.append(
            TfqmRecord(
                ordinal=idx,
                source_revision=str(row.get("source_revision", "")),
                record_type=str(row.get("type", "")),
                record_id=str(row.get("id", "")),
                stage=str(row.get("stage", "")),
                status=str(row.get("status", "")),
                joint_inputs=inputs,
                output_id=str(row.get("output", "")),
                summary=summary,
            )
        )
    return tuple(out)


def collect_wall_assets(
    revision_sha: str, all_tree_entries: dict[str, GitTreeEntry]
) -> tuple[WallAssetRecord, ...]:
    assets: list[WallAssetRecord] = []
    home = atlas_home(all_tree_entries)
    for asset_key, title, rung, name in _WALL_CATALOG:
        path = f"{home}/{name}"
        entry = all_tree_entries.get(path)
        if entry is None:
            continue
        filename = PurePosixPath(path).name
        assets.append(
            WallAssetRecord(
                asset_key=asset_key,
                title=title,
                rung=rung,
                media_type=content_type_for_path(path),
                byte_size=entry.byte_size,
                storage_key=f"walls/{revision_sha}/{filename}",
                source_path=path,
            )
        )
    return tuple(assets)


def rung_micro_tsv_catalog() -> tuple[tuple[str, str], ...]:
    return _RUNG_MICRO_TSVS
