"""F6 External Paper / arXiv / Zenodo / Lean / Rust Ingestion & Decomposition use case.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections import deque
import hashlib
import json
from pathlib import Path
import threading
from typing import Any, Dict, List, Set, Tuple
import uuid

from ..domain.models.external_ingest import (
    ALLOWED_INGEST_SCHEMES,
    DOI_PATTERN,
    IngestError,
    IngestionProposal,
    IngestSourceRequest,
    ParsedSourceDecomposition,
    RightsPolicy,
)
from ..domain.ports.dag_v2_reader_port import DagV2GraphReaderPort, DagV2StoreSnapshot
from ..domain.ports.external_ingest_port import CasIngestStorePort, SourceParserPort
from ..domain.rop import Err, Ok, Result


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.replace("\r\n", "\n").encode("utf-8")).hexdigest()


def _compute_doc_sha256(doc: Dict[str, Any]) -> str:
    payload = {
        "doc_id": doc.get("doc_id", ""),
        "title": doc.get("title", ""),
        "rule_ids": doc.get("rule_ids", []),
        "terms_applied": doc.get("terms_applied", []),
        "rationale": doc.get("rationale", ""),
        "countermodels_and_excluded_scope": doc.get("countermodels_and_excluded_scope", []),
        "witness_locators": doc.get("witness_locators", []),
    }
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


class ExternalIngestionPipeline:
    """Ingests external sources into SHA-256 CAS and stages QUARANTINED_UNVERIFIED proposals."""

    def __init__(
        self,
        reader: DagV2GraphReaderPort,
        cas_store: CasIngestStorePort,
        parser: SourceParserPort,
    ) -> None:
        self._reader = reader
        self._cas = cas_store
        self._parser = parser
        self._lock = threading.Lock()
        self._consumed_snapshots: Dict[str, Set[Tuple[int, str]]] = {}
        self._current_seq_override: Dict[str, int] = {}
        self._current_revision_override: Dict[str, str] = {}

    def ingest(self, req: IngestSourceRequest) -> Result[IngestionProposal, IngestError]:
        # 1. Authority & bucket spoof refusal (AuthorityEffect must always be None)
        if req.authority_effect != "None":
            return Err(
                IngestError(
                    code="AUTHORITY_ESCALATION_FORBIDDEN",
                    message="External ingestion requires authority_effect='None'.",
                    http_status=403,
                )
            )
        if req.requested_bucket is not None and req.requested_bucket.upper() == "DERIVED":
            return Err(
                IngestError(
                    code="UNVERIFIED_INGEST_DERIVED_FORBIDDEN",
                    message="Newly ingested nodes must enter as OWED/QUARANTINED_UNVERIFIED.",
                    http_status=422,
                )
            )
        if req.requested_gate_status is not None and req.requested_gate_status.upper() in {
            "APPROVED",
            "LEGACY_UNATTESTED",
        }:
            return Err(
                IngestError(
                    code="UNVERIFIED_INGEST_APPROVED_FORBIDDEN",
                    message="Newly ingested nodes cannot be APPROVED or LEGACY_UNATTESTED.",
                    http_status=422,
                )
            )

        # 2. Scheme & identifier validation
        scheme_clean = req.scheme.strip().lower() if isinstance(req.scheme, str) and req.scheme.strip() else None
        if scheme_clean is not None and scheme_clean not in ALLOWED_INGEST_SCHEMES:
            return Err(
                IngestError(
                    code="DISALLOWED_SCHEME",
                    message=f"Disallowed ingest scheme {req.scheme!r}; allowed: {sorted(ALLOWED_INGEST_SCHEMES)}",
                    http_status=422,
                )
            )
        if scheme_clean == "doi":
            ident = (req.identifier or "").strip()
            if not ident or DOI_PATTERN.fullmatch(ident) is None:
                return Err(
                    IngestError(
                        code="INVALID_DOI_IDENTIFIER",
                        message=f"Malformed DOI identifier: {req.identifier!r}",
                        http_status=422,
                    )
                )

        # 3. Resolve raw bytes and verify content_sha256
        filename = (req.filename or "").strip()
        if req.raw_bytes is not None:
            raw_bytes = req.raw_bytes
        elif req.content is not None:
            raw_bytes = req.content.encode("utf-8")
        elif req.source_path is not None:
            src_path = Path(req.source_path)
            if not src_path.is_file():
                return Err(
                    IngestError(
                        code="SOURCE_NOT_FOUND",
                        message=f"Source file does not exist: {req.source_path}",
                        http_status=422,
                    )
                )
            raw_bytes = src_path.read_bytes()
            if not filename:
                filename = src_path.name
        else:
            return Err(
                IngestError(
                    code="MISSING_SOURCE_CONTENT",
                    message="Either source_path, content, or raw_bytes is required.",
                    http_status=400,
                )
            )

        source_sha256 = hashlib.sha256(raw_bytes).hexdigest()
        if req.content_sha256 is not None:
            expected_sha = req.content_sha256.strip().lower()
            if expected_sha != source_sha256:
                return Err(
                    IngestError(
                        code="CONTENT_SHA256_MISMATCH",
                        message=f"HASH mismatch: content_sha256 {expected_sha!r} != actual {source_sha256!r}",
                        http_status=422,
                    )
                )

        attach_to = (req.attach_to or "").strip() if req.attach_to is not None else ""
        is_unplaced = (req.attach_to is None) or (not attach_to and req.allow_unplaced)
        if not attach_to and not is_unplaced:
            return Err(
                IngestError(
                    code="MISSING_ATTACH_TO",
                    message="attach_to DAG node ID is required (or set attach_to=None / allow_unplaced=True for unplaced intake).",
                    http_status=400,
                )
            )

        # 4. Critical section: verify attach_to (if attached), optimistic concurrency, CAS store, triage, and proposal write
        with self._lock:
            store = self._reader.load_store()
            attach_node: Dict[str, Any] = {}
            if not is_unplaced:
                if attach_to not in store.nodes:
                    return Err(
                        IngestError(
                            code="UNKNOWN_ATTACH_TO_DAG_ID",
                            message=f"attach_to DAG node {attach_to!r} does not exist in store.",
                            http_status=422,
                        )
                    )
                attach_node = store.nodes[attach_to]

            ws_key = store.workspace_root
            current_seq = self._current_seq_override.get(ws_key, store.snapshot_seq)
            current_rev_str = self._current_revision_override.get(ws_key, store.snapshot_revision)
            consumed = self._consumed_snapshots.setdefault(ws_key, set())
            snap_key = (current_seq, current_rev_str)

            if req.snapshot_revision is not None:
                if type(req.snapshot_revision) is int:
                    if req.snapshot_revision != current_seq or snap_key in consumed:
                        return Err(
                            IngestError(
                                code="OPTIMISTIC_CONCURRENCY_MISMATCH",
                                message=(
                                    f"Stale snapshot_revision {req.snapshot_revision!r}; "
                                    f"current snapshot_seq is {current_seq}"
                                ),
                                http_status=409,
                            )
                        )
                elif isinstance(req.snapshot_revision, str):
                    cleaned_rev = req.snapshot_revision.strip()
                    if not cleaned_rev or cleaned_rev != current_rev_str or snap_key in consumed:
                        return Err(
                            IngestError(
                                code="OPTIMISTIC_CONCURRENCY_MISMATCH",
                                message=(
                                    f"Stale or contended snapshot_revision {cleaned_rev!r}; "
                                    f"current revision is {current_rev_str!r}"
                                ),
                                http_status=409,
                            )
                        )
                else:
                    return Err(
                        IngestError(
                            code="INVALID_SNAPSHOT_REVISION",
                            message="snapshot_revision must be an int or string.",
                            http_status=400,
                        )
                    )
                consumed.add(snap_key)
                self._current_seq_override[ws_key] = current_seq + 1
                self._current_revision_override[ws_key] = f"{store.snapshot_revision}::next-{len(consumed)}"

            parsed = self._parser.parse(
                raw_bytes,
                filename=filename,
                media_type=req.media_type or "",
                scheme_hint=scheme_clean,
                identifier_hint=req.identifier,
                uri_hint=req.uri,
            )

            effective_rights = req.rights_policy if req.rights_policy is not None else RightsPolicy()
            allowed_rights = {"OPEN_LICENSE", "PERMISSION_GRANTED", "METADATA_ONLY", "UNKNOWN"}
            allowed_disclosure = {"PUBLIC", "PRIVATE_IDEA", "RESTRICTED"}
            allowed_roles = {"cites", "imports", "adapts", "compares", "independently_reproduces"}
            if (
                effective_rights.prose_rights.upper() not in allowed_rights
                or effective_rights.code_rights.upper() not in allowed_rights
                or effective_rights.data_rights.upper() not in allowed_rights
                or effective_rights.disclosure_terms.upper() not in allowed_disclosure
            ):
                return Err(
                    IngestError(
                        code="INVALID_RIGHTS_POLICY",
                        message="Invalid modality rights status or disclosure_terms in rights_policy.",
                        http_status=400,
                    )
                )
            if req.local_contribution_role.strip().lower() not in allowed_roles:
                return Err(
                    IngestError(
                        code="INVALID_LOCAL_CONTRIBUTION_ROLE",
                        message=f"Unsupported local_contribution_role: {req.local_contribution_role!r}",
                        http_status=400,
                    )
                )
            metadata_only = effective_rights.is_metadata_only(parsed.source_kind)
            if metadata_only:
                stub_payload = {
                    "metadata_only": True,
                    "original_source_sha256": source_sha256,
                    "work_id": req.external_work.work_id if req.external_work else parsed.detected_identifier,
                    "edition_id": req.external_edition.edition_id if req.external_edition else "",
                    "result_id": req.external_result.result_id if req.external_result else "",
                    "pinpoint_citation": req.external_result.pinpoint_citation if req.external_result else "",
                    "rights_policy": effective_rights.to_dict(source_kind=parsed.source_kind)
                    if effective_rights
                    else {},
                }
                stored_bytes = (json.dumps(stub_payload, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
                blob_record, blob_dedup = self._cas.store_blob(stored_bytes)
                blob_dict = blob_record.to_dict()
                blob_dict["body_omitted"] = True
                blob_dict["metadata_only"] = True
                blob_dict["head_excerpt"] = ""
                blob_dict["original_source_sha256"] = source_sha256
            else:
                blob_record, blob_dedup = self._cas.store_blob(raw_bytes)
                blob_dict = blob_record.to_dict()

            prior_triage = self._cas.lookup_triage(source_sha256)

            merged_defects: List[str] = list(parsed.defect_notes)
            if isinstance(prior_triage, dict):
                for note in prior_triage.get("defect_notes") or []:
                    if isinstance(note, str) and note not in merged_defects:
                        merged_defects.append(note)
                if prior_triage.get("disposition") == "DEFECT_NOTE" and not merged_defects:
                    merged_defects.append(str(prior_triage.get("note") or "DEFECT_NOTE: prior defect recorded"))

            triage_reused = prior_triage is not None
            deduplicated = blob_dedup or triage_reused

            if not triage_reused:
                self._cas.record_triage(
                    {
                        "sha256": source_sha256,
                        "embedding_text_sha256": "" if metadata_only else parsed.embedding_text_sha256,
                        "source_name": filename or parsed.detected_identifier,
                        "storage_key": blob_dict["storage_key"],
                        "disposition": "DEFECT_NOTE" if merged_defects else ("METADATA_ONLY" if metadata_only else "CONTEXT_ONLY"),
                        "note": "; ".join(merged_defects) if merged_defects else (
                            req.external_work.title if req.external_work else parsed.title
                        ),
                        "defect_notes": merged_defects,
                        "defect_reproduced": bool(merged_defects),
                        "metadata_only": metadata_only,
                    }
                )

            proposal_id = f"PROP-INGEST-{uuid.uuid4().hex[:10].upper()}"
            new_node, new_edge, terms_doc = self._build_quarantined_candidate(
                req=req,
                effective_rights=effective_rights,
                source_sha256=source_sha256,
                blob_dict=blob_dict,
                parsed=parsed,
                attach_to=attach_to,
                attach_node=attach_node,
                is_unplaced=is_unplaced,
                metadata_only=metadata_only,
                store=store,
                defect_notes=tuple(merged_defects),
            )

            edges_list = [new_edge] if new_edge is not None else []
            docs_list = [terms_doc] if terms_doc is not None else []
            proposal_v2 = {
                "schema_version": "2.0.0",
                "proposal_id": proposal_id,
                "snapshot_revision": store.snapshot_seq,
                "actor_ref": "agent:codex_papers_ingest",
                "target_kind": "subgraph",
                "gate_status": "QUARANTINED_UNVERIFIED",
                "nodes": [new_node],
                "edges": edges_list,
                "terms_docs": docs_list,
            }
            self._cas.stage_proposal(proposal_v2)

        return Ok(
            IngestionProposal(
                proposal_id=proposal_id,
                source_sha256=source_sha256,
                authority_effect="None",
                triage_status="QUARANTINED_UNVERIFIED",
                promotion_status="QUARANTINED_UNVERIFIED",
                new_nodes=(new_node,),
                new_edges=tuple(edges_list),
                embedding_text_sha256="" if metadata_only else parsed.embedding_text_sha256,
                deduplicated=deduplicated,
                triage_reused=triage_reused,
                storage_object=blob_dict,
                defect_notes=tuple(merged_defects),
                snapshot_seq=store.snapshot_seq,
            )
        )

    def _classify_subjects(
        self,
        parsed: ParsedSourceDecomposition,
        attach_node: Dict[str, Any],
        store: DagV2StoreSnapshot,
    ) -> Tuple[List[Dict[str, str]], bool]:
        subjects: List[Dict[str, str]] = []
        tax = store.taxonomy_systems
        default_codes = {
            "MSC2020": ("68Q45", "finite-state-behavior"),
            "PhySH": ("01f70d47-cbac-4b5a-8ff9-0768e722511b", "quantum-formalism"),
            "PhilPapers": ("epistemology", "epistemology"),
            "IEEE": ("control-systems", "control-systems"),
            "MeSH": ("biostatistics", "biostatistics"),
            "ATLA": ("systematic-theology", "systematic-theology"),
        }
        for sys_name in parsed.subject_hints:
            if sys_name in tax or sys_name in default_codes:
                code, label = default_codes.get(sys_name, ("general", "general"))
                sys_info = tax.get(sys_name)
                if isinstance(sys_info, dict) and isinstance(sys_info.get("codes"), list) and sys_info["codes"]:
                    code = str(sys_info["codes"][0])
                subjects.append({"system": sys_name, "code": code, "label": label})

        if not subjects:
            for s in attach_node.get("subjects") or []:
                if isinstance(s, dict) and s.get("system") and s.get("code"):
                    subjects.append(
                        {
                            "system": str(s["system"]),
                            "code": str(s["code"]),
                            **({"label": str(s["label"])} if s.get("label") else {}),
                        }
                    )
        if not subjects:
            subjects.append({"system": "MSC2020", "code": "68Q45", "label": "finite-state-behavior"})

        attach_systems = {
            str(s.get("system"))
            for s in (attach_node.get("subjects") or [])
            if isinstance(s, dict) and s.get("system")
        }
        cand_systems = {s["system"] for s in subjects}
        is_cross_domain = bool(attach_systems and cand_systems and (cand_systems != attach_systems))
        return subjects, is_cross_domain

    def _build_quarantined_candidate(
        self,
        *,
        req: IngestSourceRequest,
        effective_rights: RightsPolicy | None,
        source_sha256: str,
        blob_dict: Dict[str, Any],
        parsed: ParsedSourceDecomposition,
        attach_to: str,
        attach_node: Dict[str, Any],
        is_unplaced: bool,
        metadata_only: bool,
        store: DagV2StoreSnapshot,
        defect_notes: Tuple[str, ...],
    ) -> Tuple[Dict[str, Any], Dict[str, Any] | None, Dict[str, Any] | None]:
        ext_work = req.external_work
        ext_edition = req.external_edition
        ext_result = req.external_result

        if ext_result is not None or ext_work is not None:
            id_basis = json.dumps(
                {
                    "work_id": ext_result.work_id if ext_result else (ext_work.work_id if ext_work else ""),
                    "edition_id": ext_result.edition_id if ext_result else (ext_edition.edition_id if ext_edition else ""),
                    "result_id": ext_result.result_id if ext_result else "",
                    "pinpoint": ext_result.pinpoint_citation if ext_result else "",
                    "creators": list(
                        ext_result.result_creators
                        if ext_result
                        else (ext_work.original_creators if ext_work else ())
                    ),
                    "source_sha256": source_sha256,
                },
                sort_keys=True,
                separators=(",", ":"),
                ensure_ascii=False,
            )
            short_id = hashlib.sha256(id_basis.encode("utf-8")).hexdigest()[:10].upper()
        else:
            short_id = source_sha256[:8].upper()

        node_id = f"OWE-INGEST-{short_id}"
        subjects, _ = self._classify_subjects(parsed, attach_node, store)
        edge_kind = "motivates_bridge"
        edge_id = f"EDGE::{attach_to}::{edge_kind}::{node_id}" if not is_unplaced else ""

        holds_on = list(parsed.holds_on) or [
            str(t) for t in (attach_node.get("holds_on") or ["S0_lean_core_host"])
        ]
        defines_terms = list(parsed.defines_terms) or [f"T_ingest_{short_id.lower()}"]

        obj_loc = {
            "kind": "object_storage",
            "role": "cas_blob",
            "provider": "local_cas",
            "bucket": "omega-codex-cas",
            "storage_key": blob_dict["storage_key"],
            "content_sha256": blob_dict["content_sha256"],
            "byte_size": blob_dict["byte_size"],
            "metadata_only": metadata_only,
        }
        ext_loc = {
            "kind": "external_uri",
            "role": "source_paper",
            "scheme": parsed.detected_scheme,
            "uri": (ext_work.canonical_uri if ext_work and ext_work.canonical_uri else parsed.detected_uri),
            "identifier": parsed.detected_identifier,
            "cached_cas_sha256": source_sha256,
            "triage_disposition": "DEFECT_NOTE" if defect_notes else ("METADATA_ONLY" if metadata_only else "QUARANTINED_UNVERIFIED"),
        }
        artifacts: List[Dict[str, Any]] = [obj_loc, ext_loc]

        if not metadata_only:
            if parsed.source_kind == "lean":
                artifacts.append(
                    {
                        "kind": "lean_decl",
                        "role": "lean_theorems",
                        "module": parsed.lean_module or f"Ingest.Candidate_{short_id}",
                        "file": blob_dict["storage_key"],
                        "theorems": list(parsed.theorems),
                        "source_sha256": source_sha256,
                    }
                )
            elif parsed.source_kind == "rust":
                artifacts.append(
                    {
                        "kind": "rust_check",
                        "role": "rust_checks",
                        "crate": parsed.rust_crate,
                        "target": parsed.rust_target,
                        "test_name": parsed.rust_tests[0] if parsed.rust_tests else "external_check",
                        "bound_sha256": source_sha256,
                    }
                )

        creators = tuple(
            ext_result.result_creators
            if ext_result and ext_result.result_creators
            else (ext_work.original_creators if ext_work else ())
        )
        work_id = (ext_result.work_id if ext_result else (ext_work.work_id if ext_work else parsed.detected_identifier))
        edition_id = (
            ext_result.edition_id
            if ext_result
            else (ext_edition.edition_id if ext_edition else f"ed:{source_sha256[:12]}")
        )
        result_id = ext_result.result_id if ext_result else node_id
        pinpoint = ext_result.pinpoint_citation if ext_result else ""
        work_title = ext_work.title if ext_work and ext_work.title else parsed.title
        node_title = (ext_result.title if ext_result and ext_result.title else work_title)
        local_role = (
            ext_result.local_contribution_role
            if ext_result and ext_result.local_contribution_role
            else req.local_contribution_role
        )

        if metadata_only:
            creators_label = ", ".join(creators) if creators else "unspecified creators"
            pinpoint_label = pinpoint or "unspecified section"
            statement = (
                f"Metadata-only external reference to {node_title} ({creators_label}; "
                f"work={work_id}, edition={edition_id}, result={result_id}, pinpoint={pinpoint_label}). "
                "Protected prose/code omitted under metadata-only rights."
            )
        else:
            statement = parsed.summary.strip() or f"Quarantined candidate extracted from {parsed.detected_uri}."

        attribution_dict: Dict[str, Any] = {
            "work_id": work_id,
            "work_title": work_title,
            "edition_id": edition_id,
            "version_or_commit": ext_edition.version_or_commit if ext_edition else "",
            "result_id": result_id,
            "source_sha256": source_sha256,
            "original_creators": list(creators),
            "preferred_credit": ext_work.preferred_credit if ext_work else "",
            "pinpoint_citation": pinpoint,
            "local_contribution_role": local_role,
            "local_contributors": list(req.local_contributors),
        }

        new_node: Dict[str, Any] = {
            "schema_version": "2.0.0",
            "id": node_id,
            "code": f"O6.{short_id[:6]}",
            "title": node_title,
            "statement": statement,
            "statement_sha256": _sha256_text(statement),
            "bucket": "OWED",
            "status_detail": "UNPLACED_EXTERNAL_REFERENCE" if is_unplaced else "QUARANTINED_CANDIDATE",
            "layer": "UNPLACED" if is_unplaced else "6_OWED_BRIDGES",
            "holds_on": holds_on,
            "defines_terms": defines_terms,
            "subjects": subjects,
            "outgoing_edge_ids": [],
            "incoming_edge_ids": [] if is_unplaced else [edge_id],
            "artifacts": artifacts,
            "revision": 1,
            "gate_status": "QUARANTINED_UNVERIFIED",
            "external_attribution": attribution_dict,
        }
        if effective_rights is not None:
            new_node["rights_policy"] = effective_rights.to_dict(source_kind=parsed.source_kind)

        if is_unplaced:
            return new_node, None, None

        terms_doc: Dict[str, Any] = {
            "doc_id": f"DOC-INGEST-{short_id}",
            "title": f"Quarantined Ingestion Evidence for {node_id}",
            "rule_ids": ["RULE_EXTERNAL_INGEST_QUARANTINE_001"],
            "terms_applied": holds_on,
            "rationale": (
                f"Quarantined candidate decomposed from {parsed.detected_scheme}:{parsed.detected_identifier}; "
                "requires independent F3 verification before promotion."
            ),
            "countermodels_and_excluded_scope": (
                list(defect_notes)
                if defect_notes
                else ["Excluded pending host Lean/Rust witnesses and human sign-off."]
            ),
            "witness_locators": [obj_loc],
            "approval_status": "PENDING",
        }
        terms_doc["doc_sha256"] = _compute_doc_sha256(terms_doc)

        new_edge: Dict[str, Any] = {
            "schema_version": "2.0.0",
            "edge_id": edge_id,
            "from_id": attach_to,
            "to_id": node_id,
            "kind": edge_kind,
            "is_deductive": edge_kind != "motivates_bridge",
            "terms_applied": holds_on,
            "edge_terms_docs": [terms_doc],
            "gate_status": "QUARANTINED_UNVERIFIED",
            "note": f"Quarantined external source edge attaching {node_id} to {attach_to}.",
        }

        return new_node, new_edge, terms_doc


def find_external_result_consumers(
    store: DagV2StoreSnapshot,
    *,
    result_id: str,
    work_id: str | None = None,
    edition_id: str | None = None,
) -> List[str]:
    """Identify the exact DAG nodes consuming a corrected ExternalResult (not sibling results sharing source_sha256)."""
    target_rid = result_id.strip()
    seed_nodes: List[str] = []
    for nid, node in sorted(store.nodes.items()):
        attr = node.get("external_attribution")
        if not isinstance(attr, dict):
            continue
        if str(attr.get("result_id", "")).strip() != target_rid:
            continue
        if work_id is not None and str(attr.get("work_id", "")).strip() != work_id.strip():
            continue
        if edition_id is not None and str(attr.get("edition_id", "")).strip() != edition_id.strip():
            continue
        seed_nodes.append(nid)

    if not seed_nodes:
        return []

    outgoing_by_from: Dict[str, List[str]] = {}
    for edge in store.edges.values():
        frm = str(edge.get("from_id", "")).strip()
        to = str(edge.get("to_id", "")).strip()
        if frm and to:
            outgoing_by_from.setdefault(frm, []).append(to)

    visited: Set[str] = set()
    queue: deque[str] = deque(seed_nodes)
    while queue:
        cur = queue.popleft()
        if cur in visited:
            continue
        visited.add(cur)
        for nxt in sorted(outgoing_by_from.get(cur, ())):
            if nxt not in visited:
                queue.append(nxt)
    return sorted(visited)


__all__ = ["ExternalIngestionPipeline", "find_external_result_consumers"]
