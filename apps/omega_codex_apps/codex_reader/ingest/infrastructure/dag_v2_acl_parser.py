"""Anti-Corruption Layer parser for sharded `dag/v2/` store and `dag/taxonomy/` extensions."""

from __future__ import annotations

import hashlib
import json
from typing import Any, Callable

from ..domain.entities import (
    ArtifactLocatorRecord,
    ClaimRecord,
    EdgeRecord,
    EdgeTermsDocRecord,
    EdgeTransitionV2Record,
    EvidenceRecord,
    GateReceiptRecord,
    SubjectRefRecord,
    SubjectSystemRecord,
    TermRecord,
)
from ..domain.errors import ErrorCode, ReaderIngestError
from ..domain.ports import GitSourcePort, GitTreeEntry
from ..domain.result import Err, Ok, Result
from ..domain.value_objects import (
    MAX_INLINE_BLOB_BYTES,
    GitRevision,
    LocatorHealthStatus,
    build_bounded_excerpt,
    classify_obligation_status,
    is_deductive_edge_kind,
)


def _target_ref_for_locator(loc: dict[str, Any]) -> str:
    kind = str(loc.get("kind", ""))
    if kind in {"local_disk", "git_blob"}:
        return str(loc.get("path", ""))
    if kind == "lean_decl":
        return str(loc.get("file") or loc.get("module") or "")
    if kind == "rust_check":
        return str(loc.get("file") or f"{loc.get('crate', '')}::{loc.get('target', '')}")
    if kind == "vector_store":
        return f"{loc.get('store_id', '')}/{loc.get('file_id', '')}"
    if kind == "postgres_pgvector":
        return f"{loc.get('schema', '')}.{loc.get('table', '')}#{loc.get('primary_key', '')}"
    if kind == "graph_db":
        return str(loc.get("node_uri", ""))
    if kind == "object_storage":
        return f"{loc.get('bucket', '')}/{loc.get('storage_key', '')}"
    if kind == "external_uri":
        return str(loc.get("uri") or loc.get("identifier") or "")
    return json.dumps(loc, sort_keys=True)


def evaluate_v2_locator(
    owner_kind: str,
    owner_id: str,
    locator_ordinal: int,
    loc: dict[str, Any],
    all_entries: dict[str, GitTreeEntry],
    read_bytes: Callable[[str], bytes | None],
) -> ArtifactLocatorRecord:
    """Compute health_status and >256 KB truncation metadata for any of the 9 locator variants."""
    kind = str(loc.get("kind", "unknown"))
    role = str(loc.get("role", "unknown"))
    target_ref = _target_ref_for_locator(loc)
    expected_sha = (
        loc.get("content_sha256")
        or loc.get("source_sha256")
        or loc.get("bound_sha256")
        or loc.get("cached_cas_sha256")
    )
    if expected_sha is not None:
        expected_sha = str(expected_sha)

    health = LocatorHealthStatus.UNVERIFIED_EXTERNAL
    byte_size: int | None = int(loc["byte_size"]) if isinstance(loc.get("byte_size"), int) else None
    is_truncated = False
    body_omitted = False
    head_excerpt: str | None = None
    storage_object_sha256: str | None = expected_sha

    repo_path: str | None = None
    if kind in {"local_disk", "git_blob"}:
        repo_path = str(loc.get("path", ""))
    elif kind == "lean_decl":
        repo_path = str(loc.get("file", ""))
    elif kind == "rust_check" and loc.get("file"):
        repo_path = str(loc["file"])

    if repo_path:
        entry = all_entries.get(repo_path)
        if entry is None:
            health = LocatorHealthStatus.MISSING
        else:
            byte_size = entry.byte_size
            raw = read_bytes(repo_path)
            if raw is not None:
                actual_sha = hashlib.sha256(raw).hexdigest()
                storage_object_sha256 = actual_sha
                if expected_sha and actual_sha != expected_sha:
                    health = LocatorHealthStatus.HASH_MISMATCH
                elif len(raw) > MAX_INLINE_BLOB_BYTES:
                    is_truncated = True
                    body_omitted = True
                    head_excerpt, _ = build_bounded_excerpt(raw)
                    health = LocatorHealthStatus.TRUNCATED
                else:
                    health = LocatorHealthStatus.PRESENT
            else:
                health = LocatorHealthStatus.PRESENT
    elif kind == "rust_check" and loc.get("receipt_path"):
        rec_path = str(loc["receipt_path"])
        health = LocatorHealthStatus.PRESENT if rec_path in all_entries else LocatorHealthStatus.MISSING
    elif kind == "object_storage":
        if byte_size is not None and byte_size > MAX_INLINE_BLOB_BYTES:
            is_truncated = True
            body_omitted = True
            health = LocatorHealthStatus.TRUNCATED

    return ArtifactLocatorRecord(
        owner_kind=owner_kind,
        owner_id=owner_id,
        locator_ordinal=locator_ordinal,
        kind=kind,
        role=role,
        target_ref=target_ref,
        content_sha256=expected_sha,
        health_status=health,
        byte_size=byte_size,
        is_truncated=is_truncated,
        body_omitted=body_omitted,
        head_excerpt=head_excerpt,
        storage_object_sha256=storage_object_sha256,
        locator_json=dict(loc),
    )


def parse_dag_v2_bundle(
    revision: GitRevision,
    git_source: GitSourcePort,
    all_entries: dict[str, GitTreeEntry],
    spine_assignments: dict[str, str],
) -> Result[dict[str, Any], ReaderIngestError]:
    """Parse sharded `dag/v2/` store and `dag/taxonomy/` registries into domain records."""

    def read_text_bytes(path: str) -> bytes | None:
        if path not in all_entries:
            return None
        res = git_source.read_file(revision, path)
        return res.value if res.is_ok() else None

    manifest_raw = read_text_bytes("dag/v2/manifest.json")
    if manifest_raw is None:
        return Err(ReaderIngestError(ErrorCode.MISSING_REQUIRED_FILE, "Missing dag/v2/manifest.json"))
    try:
        manifest = json.loads(manifest_raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        return Err(ReaderIngestError(ErrorCode.MALFORMED_SOURCE_DATA, f"Malformed dag/v2/manifest.json: {exc}"))

    dag_schema_version = str(manifest.get("schema_version", "2.0.0"))
    snapshot_seq = int(manifest.get("snapshot_seq", 1))

    # Subject systems registry
    subject_systems: list[SubjectSystemRecord] = []
    sys_raw = read_text_bytes("dag/taxonomy/subject_systems.json")
    if sys_raw is not None:
        try:
            sys_items = json.loads(sys_raw.decode("utf-8"))
            if isinstance(sys_items, list):
                for item in sys_items:
                    if isinstance(item, dict) and item.get("system"):
                        subject_systems.append(
                            SubjectSystemRecord(
                                system=str(item["system"]),
                                domain=str(item.get("domain", "")),
                                label=str(item.get("label", "")),
                                url=str(item["url"]) if item.get("url") else None,
                                code_pattern=str(item["code_pattern"]) if item.get("code_pattern") else None,
                                cross_domain_default_edge=str(
                                    item.get("cross_domain_default_edge", "motivates_bridge")
                                ),
                                verifier_adapter=str(item["verifier_adapter"])
                                if item.get("verifier_adapter")
                                else None,
                            )
                        )
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            return Err(ReaderIngestError(ErrorCode.MALFORMED_SOURCE_DATA, f"Malformed subject_systems.json: {exc}"))

    # Terms catalog
    terms: list[TermRecord] = []
    tc_raw = read_text_bytes("dag/v2/indexes/terms_catalog.json")
    if tc_raw is not None:
        try:
            tc_obj = json.loads(tc_raw.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            return Err(
                ReaderIngestError(
                    ErrorCode.MALFORMED_SOURCE_DATA,
                    f"Malformed dag/v2/indexes/terms_catalog.json: {exc}",
                )
            )
        if not isinstance(tc_obj, dict):
            return Err(
                ReaderIngestError(
                    ErrorCode.MALFORMED_SOURCE_DATA,
                    "dag/v2/indexes/terms_catalog.json must be a JSON object",
                )
            )
        for term_name, supplier in sorted(tc_obj.items()):
            if isinstance(supplier, str):
                terms.append(TermRecord(term_name=term_name, supplier_claim_id=supplier))
            elif isinstance(supplier, dict) and supplier.get("supplier_id"):
                terms.append(TermRecord(term_name=term_name, supplier_claim_id=str(supplier["supplier_id"])))

    # Sharded terms_docs
    terms_docs_by_id: dict[str, dict[str, Any]] = {}
    for path in sorted(p for p in all_entries if p.startswith("dag/v2/terms_docs/") and p.endswith(".json")):
        raw = read_text_bytes(path)
        if raw is None:
            continue
        try:
            doc = json.loads(raw.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            return Err(
                ReaderIngestError(
                    ErrorCode.MALFORMED_SOURCE_DATA,
                    f"Malformed v2 terms_doc {path}: {exc}",
                )
            )
        if isinstance(doc, dict) and doc.get("doc_id"):
            terms_docs_by_id[str(doc["doc_id"])] = doc

    # Sharded nodes
    claims: list[ClaimRecord] = []
    claim_subjects: list[SubjectRefRecord] = []
    evidence: list[EvidenceRecord] = []
    locators: list[ArtifactLocatorRecord] = []
    ev_ord = 0
    for path in sorted(p for p in all_entries if p.startswith("dag/v2/nodes/") and p.endswith(".json")):
        raw = read_text_bytes(path)
        if raw is None:
            continue
        try:
            n = json.loads(raw.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            return Err(ReaderIngestError(ErrorCode.MALFORMED_SOURCE_DATA, f"Malformed v2 node {path}: {exc}"))
        nid = str(n["id"])
        bucket = str(n.get("bucket", "OWED"))
        status_detail = str(n.get("status_detail", "OPEN_PROOF_OBLIGATION"))
        cls_status = classify_obligation_status(bucket, status_detail)
        subjects_raw = n.get("subjects") or []
        prim_key: str | None = None
        prim_code: str | None = None
        for sref in subjects_raw:
            if not isinstance(sref, dict):
                continue
            role = str(sref.get("role", "primary"))
            sys_name = str(sref.get("system", ""))
            code = str(sref.get("code", ""))
            key = str(sref.get("key") or code)
            label = str(sref.get("label") or key)
            if role == "primary" and prim_key is None:
                prim_key = key
                prim_code = code
            claim_subjects.append(
                SubjectRefRecord(
                    claim_id=nid,
                    subject_role=role,
                    subject_system=sys_name,
                    subject_code=code,
                    subject_key=key,
                    subject_label=label,
                    review_slug=str(sref["review_slug"]) if sref.get("review_slug") else None,
                    statement_sha256=str(sref["statement_sha256"]) if sref.get("statement_sha256") else None,
                )
            )

        stmt = str(n.get("statement", ""))
        stmt_sha = str(n.get("statement_sha256") or hashlib.sha256(stmt.encode("utf-8")).hexdigest())
        raw_arts = n.get("artifacts") or []
        for idx, loc in enumerate(raw_arts):
            if not isinstance(loc, dict):
                continue
            loc_rec = evaluate_v2_locator(
                owner_kind="node",
                owner_id=nid,
                locator_ordinal=idx,
                loc=loc,
                all_entries=all_entries,
                read_bytes=read_text_bytes,
            )
            locators.append(loc_rec)
            evidence.append(
                EvidenceRecord(
                    ordinal=ev_ord,
                    claim_id=nid,
                    role=loc_rec.role,
                    raw_ref=loc_rec.target_ref,
                    resolved_path=loc_rec.target_ref if loc_rec.kind in {"local_disk", "git_blob", "lean_decl", "rust_check"} else None,
                    fragment=None,
                    symbol=str(loc.get("symbol")) if loc.get("symbol") else None,
                    annotation=loc_rec.health_status.value,
                    path_exists=loc_rec.health_status in {LocatorHealthStatus.PRESENT, LocatorHealthStatus.TRUNCATED},
                )
            )
            ev_ord += 1

        claims.append(
            ClaimRecord(
                id=nid,
                code=str(n.get("code", nid)),
                title=str(n.get("title", "")),
                statement=stmt,
                bucket=bucket,
                status_detail=status_detail,
                status_category=cls_status.category,
                is_open_obligation=cls_status.is_open_obligation,
                layer=str(n.get("layer", "")),
                place=spine_assignments.get(nid, "Unplaced"),
                holds_on=tuple(str(x) for x in (n.get("holds_on") or ())),
                defines_terms=tuple(str(x) for x in (n.get("defines_terms") or ())),
                statement_sha256=stmt_sha,
                metadata={
                    k: v
                    for k, v in n.items()
                    if k
                    not in {
                        "id",
                        "code",
                        "title",
                        "statement",
                        "bucket",
                        "status_detail",
                        "layer",
                        "holds_on",
                        "defines_terms",
                        "statement_sha256",
                    }
                },
                gate_status=str(n.get("gate_status", "LEGACY_UNATTESTED")),
                revision=int(n.get("revision", 1)),
                gate_receipt_sha256=str(n["gate_receipt_sha256"]) if n.get("gate_receipt_sha256") else None,
                primary_subject_key=prim_key,
                primary_subject_code=prim_code,
                taxonomy_review=n.get("taxonomy_review") if isinstance(n.get("taxonomy_review"), dict) else None,
                outgoing_edge_ids=tuple(str(x) for x in (n.get("outgoing_edge_ids") or ())),
                incoming_edge_ids=tuple(str(x) for x in (n.get("incoming_edge_ids") or ())),
            )
        )

    # Sharded edges
    edges_v1: list[EdgeRecord] = []
    edges_v2: list[EdgeTransitionV2Record] = []
    edge_terms_docs: list[EdgeTermsDocRecord] = []
    edge_ord = 0
    for path in sorted(p for p in all_entries if p.startswith("dag/v2/edges/") and p.endswith(".json")):
        raw = read_text_bytes(path)
        if raw is None:
            continue
        try:
            e = json.loads(raw.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            return Err(
                ReaderIngestError(
                    ErrorCode.MALFORMED_SOURCE_DATA,
                    f"Malformed v2 edge {path}: {exc}",
                )
            )
        eid = str(e["edge_id"])
        from_id = str(e["from_id"])
        to_id = str(e["to_id"])
        kind = str(e.get("kind", "derives"))
        is_ded = bool(e.get("is_deductive", is_deductive_edge_kind(kind)))
        note = str(e.get("note", ""))
        edges_v1.append(
            EdgeRecord(
                ordinal=edge_ord,
                from_id=from_id,
                to_id=to_id,
                kind=kind,
                is_deductive=is_ded,
                note=note,
            )
        )
        edge_ord += 1
        edges_v2.append(
            EdgeTransitionV2Record(
                edge_id=eid,
                from_id=from_id,
                to_id=to_id,
                kind=kind,
                is_deductive=is_ded,
                premise_group_ids=tuple(str(x) for x in (e.get("premise_group_ids") or ())),
                terms_applied=tuple(str(x) for x in (e.get("terms_applied") or ())),
                gate_status=str(e.get("gate_status", "LEGACY_UNATTESTED")),
                gate_receipt_sha256=str(e["gate_receipt_sha256"]) if e.get("gate_receipt_sha256") else None,
                note=note,
                note_sha256=str(e["note_sha256"]) if e.get("note_sha256") else None,
            )
        )
        for doc_ord, ref in enumerate(e.get("edge_terms_docs") or ()):
            doc_obj = ref if isinstance(ref, dict) else terms_docs_by_id.get(str(ref))
            if not isinstance(doc_obj, dict):
                continue
            doc_id = str(doc_obj["doc_id"])
            w_locs = [w for w in (doc_obj.get("witness_locators") or ()) if isinstance(w, dict)]
            for l_ord, w_loc in enumerate(w_locs):
                locators.append(
                    evaluate_v2_locator(
                        owner_kind="edge_terms_doc",
                        owner_id=doc_id,
                        locator_ordinal=l_ord,
                        loc=w_loc,
                        all_entries=all_entries,
                        read_bytes=read_text_bytes,
                    )
                )
            edge_terms_docs.append(
                EdgeTermsDocRecord(
                    edge_id=eid,
                    doc_ordinal=doc_ord,
                    doc_id=doc_id,
                    title=str(doc_obj.get("title", doc_id)),
                    rule_ids=tuple(str(x) for x in (doc_obj.get("rule_ids") or ())),
                    terms_applied=tuple(str(x) for x in (doc_obj.get("terms_applied") or ())),
                    rationale=str(doc_obj.get("rationale", "")),
                    countermodels_and_excluded_scope=tuple(
                        str(x) for x in (doc_obj.get("countermodels_and_excluded_scope") or ())
                    ),
                    witness_locators=tuple(w_locs),
                    approval_status=str(doc_obj.get("approval_status", "LEGACY_UNATTESTED")),
                    doc_sha256=str(doc_obj.get("doc_sha256", "")),
                    reviewer_ref=str(doc_obj["reviewer_ref"]) if doc_obj.get("reviewer_ref") else None,
                )
            )

    # Gate receipts
    gate_receipts: list[GateReceiptRecord] = []
    for path in sorted(p for p in all_entries if p.startswith("dag/v2/receipts/gates/") and p.endswith(".json")):
        raw = read_text_bytes(path)
        if raw is None:
            continue
        try:
            rec = json.loads(raw.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            return Err(
                ReaderIngestError(
                    ErrorCode.MALFORMED_SOURCE_DATA,
                    f"Malformed v2 gate receipt {path}: {exc}",
                )
            )
        if isinstance(rec, dict) and rec.get("receipt_sha256"):
            gate_receipts.append(
                GateReceiptRecord(
                    receipt_sha256=str(rec["receipt_sha256"]),
                    target_id=str(rec.get("target_id", "")),
                    target_kind=str(rec.get("target_kind", "node")),
                    mode=str(rec["mode"]) if rec.get("mode") else None,
                    status=str(rec.get("status", "BLOCKED")),
                    checks=tuple(c for c in (rec.get("checks") or ()) if isinstance(c, dict)),
                    summary=dict(rec.get("summary") or {}),
                    evaluated_at_utc=str(rec.get("evaluated_at_utc", "")),
                )
            )

    return Ok(
        {
            "dag_schema_version": dag_schema_version,
            "snapshot_seq": snapshot_seq,
            "terms": tuple(terms),
            "claims": tuple(claims),
            "edges": tuple(edges_v1),
            "evidence": tuple(evidence),
            "subject_systems": tuple(subject_systems),
            "claim_subjects": tuple(claim_subjects),
            "edges_v2": tuple(edges_v2),
            "edge_terms_docs": tuple(edge_terms_docs),
            "artifact_locators": tuple(locators),
            "gate_receipts": tuple(gate_receipts),
        }
    )
