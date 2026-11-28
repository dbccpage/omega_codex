"""Pure use cases for staged proposals (AuthorityEffect: None), Rust gate verification, and leases."""

from __future__ import annotations

import copy
import hashlib
import uuid

from ..domain.v2_models import (
    ApiError,
    ApiErrorCode,
    Err,
    LeaseClaimRequest,
    LeaseClaimResult,
    Ok,
    ProposalEdgeInput,
    ProposalNodeInput,
    ProposalRecord,
    Result,
    compute_doc_sha256,
    parse_optional_list,
    parse_strict_int,
)
from ..domain.v2_ports import DagV2ReadPort, ProposalAndLeasePort, RustGateVerifierPort


class CreateNodeProposalUseCase:
    def __init__(self, read_port: DagV2ReadPort, repo: ProposalAndLeasePort) -> None:
        self._read = read_port
        self._repo = repo

    def execute(self, req: ProposalNodeInput) -> Result[ProposalRecord, ApiError]:
        cur_seq = self._read.current_snapshot_seq()
        if req.snapshot_revision != cur_seq:
            return Err(
                ApiError(
                    ApiErrorCode.OPTIMISTIC_CONCURRENCY_MISMATCH,
                    f"Stale snapshot_revision {req.snapshot_revision}; current snapshot_seq is {cur_seq}",
                    409,
                    details={"expected_snapshot_revision": cur_seq, "received": req.snapshot_revision},
                )
            )

        raw = dict(req.node)
        nid = str(raw.get("id", "")).strip()
        title = str(raw.get("title", "")).strip()
        stmt = str(raw.get("statement", "")).strip()
        if not nid or not title or not stmt:
            return Err(
                ApiError(ApiErrorCode.VALIDATION_ERROR, "node.id, node.title, and node.statement are required", 400)
            )

        lease_res = self._repo.check_lease_conflict(
            nid, req.snapshot_revision, req.actor_ref, req.lease_token
        )
        if lease_res.is_err():
            return Err(lease_res.error)
        if req.lease_token and not lease_res.value:
            return Err(ApiError(ApiErrorCode.LEASE_CONFLICT, "Invalid or expired lease_token", 409))

        rev_raw = raw.get("revision", 1) if "revision" in raw else 1
        rev_res = parse_strict_int(rev_raw, "node.revision", minimum=1)
        if rev_res.is_err():
            return Err(rev_res.error)

        list_fields: dict[str, list[object] | None] = {}
        for fname in (
            "holds_on",
            "defines_terms",
            "subjects",
            "outgoing_edge_ids",
            "incoming_edge_ids",
            "artifacts",
        ):
            l_res = parse_optional_list(raw.get(fname), f"node.{fname}")
            if l_res.is_err():
                return Err(l_res.error)
            list_fields[fname] = l_res.value

        if "taxonomy_review" in raw and raw["taxonomy_review"] is not None and not isinstance(raw["taxonomy_review"], dict):
            return Err(ApiError(ApiErrorCode.VALIDATION_ERROR, "node.taxonomy_review must be a JSON object", 400))
        if "claim_alignment" in raw and raw["claim_alignment"] is not None and not isinstance(raw["claim_alignment"], dict):
            return Err(ApiError(ApiErrorCode.VALIDATION_ERROR, "node.claim_alignment must be a JSON object", 400))
        if "discrepancy_record" in raw and raw["discrepancy_record"] is not None and not isinstance(raw["discrepancy_record"], dict):
            return Err(ApiError(ApiErrorCode.VALIDATION_ERROR, "node.discrepancy_record must be a JSON object", 400))

        stmt_sha = str(raw.get("statement_sha256") or hashlib.sha256(stmt.encode("utf-8")).hexdigest())
        holds_on_val = list_fields["holds_on"] if list_fields["holds_on"] else ["S0_lean_core_host"]
        staged_node: dict[str, object] = {
            "schema_version": "2.0.0",
            "id": nid,
            "code": str(raw.get("code") or nid),
            "title": title,
            "statement": stmt,
            "statement_sha256": stmt_sha,
            # Strictly stage new node proposals as OWED / QUARANTINED_UNVERIFIED (AuthorityEffect: None)
            "bucket": "OWED",
            "status_detail": str(raw.get("status_detail") or "OPEN_PROOF_OBLIGATION"),
            "layer": str(raw.get("layer") or "1_CORE"),
            "holds_on": holds_on_val,
            "defines_terms": list_fields["defines_terms"] or [],
            "subjects": list_fields["subjects"] or [],
            "outgoing_edge_ids": list_fields["outgoing_edge_ids"] or [],
            "incoming_edge_ids": list_fields["incoming_edge_ids"] or [],
            "artifacts": list_fields["artifacts"] or [],
            "revision": rev_res.value,
            "gate_status": "QUARANTINED_UNVERIFIED",
        }
        if isinstance(raw.get("taxonomy_review"), dict):
            staged_node["taxonomy_review"] = raw["taxonomy_review"]
        if isinstance(raw.get("claim_alignment"), dict):
            staged_node["claim_alignment"] = raw["claim_alignment"]
        if isinstance(raw.get("discrepancy_record"), dict):
            staged_node["discrepancy_record"] = raw["discrepancy_record"]

        proposal_id = f"PROP-NODE-{nid}-{uuid.uuid4().hex[:8]}"
        payload: dict[str, object] = {
            "schema_version": "2.0.0",
            "proposal_id": proposal_id,
            "snapshot_revision": req.snapshot_revision,
            "actor_ref": req.actor_ref,
            "target_kind": "node",
            "gate_status": "QUARANTINED_UNVERIFIED",
            "nodes": [staged_node],
            "edges": [],
            "terms_docs": [],
        }
        record = ProposalRecord(
            proposal_id=proposal_id,
            snapshot_revision=req.snapshot_revision,
            target_kind="node",
            actor_ref=req.actor_ref,
            gate_status="QUARANTINED_UNVERIFIED",
            payload=payload,
            authority_effect="None",
            bucket="OWED",
        )
        return self._repo.save_proposal(record)


class CreateEdgeProposalUseCase:
    def __init__(self, read_port: DagV2ReadPort, repo: ProposalAndLeasePort) -> None:
        self._read = read_port
        self._repo = repo

    def execute(self, req: ProposalEdgeInput) -> Result[ProposalRecord, ApiError]:
        cur_seq = self._read.current_snapshot_seq()
        if req.snapshot_revision != cur_seq:
            return Err(
                ApiError(
                    ApiErrorCode.OPTIMISTIC_CONCURRENCY_MISMATCH,
                    f"Stale snapshot_revision {req.snapshot_revision}; current snapshot_seq is {cur_seq}",
                    409,
                    details={"expected_snapshot_revision": cur_seq, "received": req.snapshot_revision},
                )
            )

        raw_edge = dict(req.edge)
        from_id = str(raw_edge.get("from_id", "")).strip()
        to_id = str(raw_edge.get("to_id", "")).strip()
        kind = str(raw_edge.get("kind", "derives")).strip()
        note = str(raw_edge.get("note", "")).strip()
        if not from_id or not to_id or not note:
            return Err(
                ApiError(ApiErrorCode.VALIDATION_ERROR, "edge.from_id, edge.to_id, and edge.note are required", 400)
            )
        if kind not in {"derives", "supplies_terms", "extends_to", "discharges", "motivates_bridge"}:
            return Err(ApiError(ApiErrorCode.VALIDATION_ERROR, f"Invalid edge kind: {kind!r}", 400))

        edge_docs_res = parse_optional_list(raw_edge.get("edge_terms_docs"), "edge.edge_terms_docs")
        if edge_docs_res.is_err():
            return Err(edge_docs_res.error)
        terms_applied_res = parse_optional_list(raw_edge.get("terms_applied"), "edge.terms_applied")
        if terms_applied_res.is_err():
            return Err(terms_applied_res.error)
        premise_groups_res = parse_optional_list(raw_edge.get("premise_group_ids"), "edge.premise_group_ids")
        if premise_groups_res.is_err():
            return Err(premise_groups_res.error)
        discharged_terms_res = parse_optional_list(raw_edge.get("discharged_terms"), "edge.discharged_terms")
        if discharged_terms_res.is_err():
            return Err(discharged_terms_res.error)

        for idx, d in enumerate(req.terms_docs):
            if not isinstance(d, dict):
                return Err(ApiError(ApiErrorCode.VALIDATION_ERROR, f"terms_docs[{idx}] must be a JSON object", 400))
            for doc_list_field in (
                "rule_ids",
                "terms_applied",
                "countermodels_and_excluded_scope",
                "witness_locators",
            ):
                dl_res = parse_optional_list(d.get(doc_list_field), f"terms_docs[{idx}].{doc_list_field}")
                if dl_res.is_err():
                    return Err(dl_res.error)

        from_res = self._read.get_node(from_id)
        if from_res.is_err():
            return Err(from_res.error)
        to_res = self._read.get_node(to_id)
        if to_res.is_err():
            return Err(to_res.error)

        edge_id = str(raw_edge.get("edge_id") or f"EDGE::{from_id}::{kind}::{to_id}")
        matched_any = False
        for target_id in dict.fromkeys((to_id, from_id, edge_id)):
            lease_res = self._repo.check_lease_conflict(
                target_id, req.snapshot_revision, req.actor_ref, req.lease_token
            )
            if lease_res.is_err():
                return Err(lease_res.error)
            matched_any = matched_any or lease_res.value
        if req.lease_token and not matched_any:
            return Err(ApiError(ApiErrorCode.LEASE_CONFLICT, "Invalid or expired lease_token", 409))

        is_deductive = kind != "motivates_bridge"

        # Update bidirectional endpoint node arrays in ProposalV2.nodes for Rust validation
        from_node = dict(from_res.value.node)
        raw_from_out = from_node.get("outgoing_edge_ids")
        from_out = list(raw_from_out) if isinstance(raw_from_out, list) else []
        if edge_id not in from_out:
            from_out.append(edge_id)
        from_node["outgoing_edge_ids"] = from_out

        to_node = dict(to_res.value.node)
        raw_to_in = to_node.get("incoming_edge_ids")
        to_in = list(raw_to_in) if isinstance(raw_to_in, list) else []
        if edge_id not in to_in:
            to_in.append(edge_id)
        to_node["incoming_edge_ids"] = to_in

        prepared_docs: list[dict[str, object]] = []
        for d in req.terms_docs:
            doc = dict(d)
            if not doc.get("doc_sha256"):
                doc["doc_sha256"] = compute_doc_sha256(doc)
            prepared_docs.append(doc)

        edge_docs_field = (
            edge_docs_res.value
            if edge_docs_res.value
            else [d.get("doc_id") for d in prepared_docs if d.get("doc_id")]
        )
        staged_edge: dict[str, object] = {
            "schema_version": "2.0.0",
            "edge_id": edge_id,
            "from_id": from_id,
            "to_id": to_id,
            "kind": kind,
            "is_deductive": is_deductive,
            "terms_applied": terms_applied_res.value or [],
            "edge_terms_docs": edge_docs_field,
            # Staged strictly as QUARANTINED_UNVERIFIED regardless of caller-supplied gate_status
            "gate_status": "QUARANTINED_UNVERIFIED",
            "note": note,
            "note_sha256": hashlib.sha256(note.encode("utf-8")).hexdigest(),
        }
        if premise_groups_res.value is not None:
            staged_edge["premise_group_ids"] = premise_groups_res.value
        if discharged_terms_res.value is not None:
            staged_edge["discharged_terms"] = discharged_terms_res.value

        proposal_id = f"PROP-EDGE-{uuid.uuid4().hex[:10]}"
        payload: dict[str, object] = {
            "schema_version": "2.0.0",
            "proposal_id": proposal_id,
            "snapshot_revision": req.snapshot_revision,
            "actor_ref": req.actor_ref,
            "target_kind": "edge",
            "gate_status": "QUARANTINED_UNVERIFIED",
            "nodes": [from_node, to_node],
            "edges": [staged_edge],
            "terms_docs": prepared_docs,
        }
        record = ProposalRecord(
            proposal_id=proposal_id,
            snapshot_revision=req.snapshot_revision,
            target_kind="edge",
            actor_ref=req.actor_ref,
            gate_status="QUARANTINED_UNVERIFIED",
            payload=payload,
            authority_effect="None",
        )
        return self._repo.save_proposal(record)


class VerifyProposalUseCase:
    """Strictly delegates proposal verification to sovereign Rust dag_v2_gate (never self-approves)."""

    def __init__(self, repo: ProposalAndLeasePort, gate: RustGateVerifierPort) -> None:
        self._repo = repo
        self._gate = gate

    def execute(self, proposal_id: str) -> Result[ProposalRecord, ApiError]:
        prop_res = self._repo.get_proposal(proposal_id.strip())
        if prop_res.is_err():
            return Err(prop_res.error)
        proposal = prop_res.value

        # Build an isolated candidate copy for Rust dag_v2_gate evaluation while keeping
        # staged proposal.payload immutable (AuthorityEffect remains None).
        candidate_payload = copy.deepcopy(proposal.payload)
        raw_nodes = candidate_payload.get("nodes")
        nodes_by_id: dict[str, dict[str, object]] = {}
        if isinstance(raw_nodes, list):
            for node in raw_nodes:
                if isinstance(node, dict):
                    nid = str(node.get("id", ""))
                    if nid:
                        nodes_by_id[nid] = node
                    if (
                        proposal.target_kind == "node"
                        and node.get("bucket") == "OWED"
                        and node.get("gate_status") == "QUARANTINED_UNVERIFIED"
                    ):
                        node["gate_status"] = "OWED"
        raw_edges = candidate_payload.get("edges")
        if isinstance(raw_edges, list):
            for edge in raw_edges:
                if isinstance(edge, dict) and edge.get("gate_status") == "QUARANTINED_UNVERIFIED":
                    to_node = nodes_by_id.get(str(edge.get("to_id", "")))
                    target_is_derived = isinstance(to_node, dict) and to_node.get("bucket") == "DERIVED"
                    if edge.get("is_deductive", True) or target_is_derived:
                        edge["gate_status"] = "APPROVED"

        gate_res = self._gate.verify_proposal(candidate_payload)
        if gate_res.is_err():
            return Err(gate_res.error)
        receipt = gate_res.value
        status = str(receipt.get("status", "BLOCKED")).upper()
        new_gate_status = "APPROVED" if status == "PASS" else ("QUARANTINED_UNVERIFIED" if status == "QUARANTINED" else "BLOCKED")

        upd_res = self._repo.update_proposal_verification(proposal.proposal_id, new_gate_status, receipt)
        if upd_res.is_err():
            return Err(upd_res.error)
        updated = upd_res.value

        if status != "PASS":
            checks = receipt.get("checks") or []
            all_failures: list[str] = []
            if isinstance(checks, list):
                for chk in checks:
                    if isinstance(chk, dict):
                        for f in chk.get("failures") or []:
                            all_failures.append(str(f))
            is_occ = any("OPTIMISTIC_CONCURRENCY_MISMATCH" in f for f in all_failures)
            err_code = ApiErrorCode.OPTIMISTIC_CONCURRENCY_MISMATCH if is_occ else ApiErrorCode.GATE_BLOCKED
            http_status = 409 if is_occ else 422
            return Err(
                ApiError(
                    err_code,
                    f"Sovereign dag_v2_gate returned {status}",
                    http_status,
                    details={
                        "proposal_id": updated.proposal_id,
                        "gate_status": updated.gate_status,
                        "gate_receipt": receipt,
                    },
                )
            )
        return Ok(updated)


class ClaimLeaseUseCase:
    def __init__(self, read_port: DagV2ReadPort, repo: ProposalAndLeasePort) -> None:
        self._read = read_port
        self._repo = repo

    def execute(self, req: LeaseClaimRequest) -> Result[LeaseClaimResult, ApiError]:
        if not req.claim_id.strip() or not req.holder_id.strip():
            return Err(ApiError(ApiErrorCode.VALIDATION_ERROR, "claim_id and holder_id are required", 400))
        if req.ttl_seconds < 10 or req.ttl_seconds > 86400:
            return Err(ApiError(ApiErrorCode.VALIDATION_ERROR, "ttl_seconds must be between 10 and 86400", 400))
        cur_seq = self._read.current_snapshot_seq()
        if req.snapshot_revision != cur_seq:
            return Err(
                ApiError(
                    ApiErrorCode.OPTIMISTIC_CONCURRENCY_MISMATCH,
                    f"Stale snapshot_revision {req.snapshot_revision}; current snapshot_seq is {cur_seq}",
                    409,
                )
            )
        res = self._repo.claim_lease(req)
        if res.is_err():
            return Err(res.error)
        if not res.value.acquired:
            return Err(
                ApiError(
                    ApiErrorCode.LEASE_CONFLICT,
                    f"Lease for ({req.claim_id}, {req.snapshot_revision}) is held by {res.value.holder_id}",
                    409,
                    details={
                        "claim_id": res.value.claim_id,
                        "snapshot_revision": res.value.snapshot_revision,
                        "holder_id": res.value.holder_id,
                        "expires_at_utc": res.value.expires_at_utc,
                    },
                )
            )
        return res
