"""Pure domain models and deterministic patch-application rules for T10 Atomic Snapshot Publication.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from typing import Any, Mapping

from ..rop import AtlasErrorCode, Err, Ok, Refusal, Result


def compute_snapshot_etag(
    *,
    snapshot_seq: int,
    nodes: Mapping[str, Mapping[str, Any]],
    edges: Mapping[str, Mapping[str, Any]],
) -> str:
    """Compute canonical SHA-256 ETag over snapshot_seq, sorted nodes, and sorted edges."""
    payload = {
        "snapshot_seq": snapshot_seq,
        "nodes": {k: nodes[k] for k in sorted(nodes)},
        "edges": {k: edges[k] for k in sorted(edges)},
    }
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def compute_patch_payload_digest(patch: "ProposalPatch") -> str:
    """Compute canonical digest of a ProposalPatch payload for idempotent retry verification."""
    payload = {
        "base_snapshot_seq": patch.base_snapshot_seq,
        "base_etag": patch.base_etag,
        "upsert_nodes": {k: patch.upsert_nodes[k] for k in sorted(patch.upsert_nodes)},
        "upsert_edges": {k: patch.upsert_edges[k] for k in sorted(patch.upsert_edges)},
        "remove_edge_ids": sorted(patch.remove_edge_ids),
        "retract_node_ids": sorted(patch.retract_node_ids),
    }
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


@dataclass(frozen=True)
class ProposalPatch:
    """Typed atomic mutation proposal bound to base_snapshot_seq and base_etag."""

    patch_id: str
    idempotency_key: str
    base_snapshot_seq: int
    base_etag: str
    upsert_nodes: Mapping[str, Mapping[str, Any]]
    upsert_edges: Mapping[str, Mapping[str, Any]]
    remove_edge_ids: tuple[str, ...] = ()
    retract_node_ids: tuple[str, ...] = ()
    actor_ref: str = "agent:dag_v2_publisher"
    authority_effect: str = "None"


@dataclass(frozen=True)
class SnapshotManifest:
    """Immutable published snapshot metadata record."""

    snapshot_seq: int
    snapshot_revision: str
    etag: str
    parent_snapshot_seq: int | None
    node_count: int
    edge_count: int
    applied_patch_id: str | None
    idempotency_key: str | None
    storage_dir_rel: str
    authority_effect: str = "None"


@dataclass(frozen=True)
class RecoveryReport:
    """Outcome of crash-before-publish or crash-after-publish journal recovery."""

    active_snapshot_seq: int
    active_etag: str
    aborted_staging_dirs: tuple[str, ...]
    reconciled_journal_entries: int


def apply_patch_with_endpoint_sync(
    *,
    base_nodes: Mapping[str, Mapping[str, Any]],
    base_edges: Mapping[str, Mapping[str, Any]],
    patch: ProposalPatch,
) -> Result[tuple[dict[str, dict[str, Any]], dict[str, dict[str, Any]]], Refusal]:
    """Apply a ProposalPatch while strictly maintaining bidirectional endpoint arrays during migration."""
    if patch.authority_effect != "None":
        return Err(
            Refusal(
                AtlasErrorCode.VALIDATION_ERROR,
                f"ProposalPatch must declare authority_effect='None', got {patch.authority_effect!r}.",
            )
        )
    if not patch.patch_id.strip() or not patch.idempotency_key.strip():
        return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, "patch_id and idempotency_key are required."))

    nodes: dict[str, dict[str, Any]] = {
        k: {
            **dict(v),
            "outgoing_edge_ids": list(v.get("outgoing_edge_ids") or []),
            "incoming_edge_ids": list(v.get("incoming_edge_ids") or []),
        }
        for k, v in base_nodes.items()
    }
    edges: dict[str, dict[str, Any]] = {k: dict(v) for k, v in base_edges.items()}

    # 1. Remove retracted nodes and any edges attached to them
    for rn in patch.retract_node_ids:
        nodes.pop(rn, None)
        for eid in list(edges.keys()):
            e = edges[eid]
            if str(e.get("from_id", "")) == rn or str(e.get("to_id", "")) == rn:
                edges.pop(eid, None)

    # 2. Remove explicitly deleted edges
    for re_id in patch.remove_edge_ids:
        edges.pop(re_id, None)

    # 3. Upsert nodes
    for nid, ndata in patch.upsert_nodes.items():
        clean_n = dict(ndata)
        clean_n["id"] = nid
        clean_n["outgoing_edge_ids"] = list(clean_n.get("outgoing_edge_ids") or [])
        clean_n["incoming_edge_ids"] = list(clean_n.get("incoming_edge_ids") or [])
        nodes[nid] = clean_n

    # 4. Upsert edges (verifying endpoints exist)
    for eid, edata in patch.upsert_edges.items():
        clean_e = dict(edata)
        clean_e["edge_id"] = eid
        frm = str(clean_e.get("from_id", "")).strip()
        to = str(clean_e.get("to_id", "")).strip()
        if frm not in nodes or to not in nodes:
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    f"Edge {eid!r} references missing endpoint(s): from={frm!r}, to={to!r}.",
                )
            )
        edges[eid] = clean_e

    # 5. Deterministically rebuild bidirectional endpoint arrays so legacy and v2 consumers stay consistent
    for n in nodes.values():
        n["outgoing_edge_ids"] = []
        n["incoming_edge_ids"] = []
    for eid in sorted(edges.keys()):
        e = edges[eid]
        frm = str(e.get("from_id", "")).strip()
        to = str(e.get("to_id", "")).strip()
        if frm not in nodes or to not in nodes:
            return Err(
                Refusal(
                    AtlasErrorCode.VALIDATION_ERROR,
                    f"Dangling edge {eid!r} after patch application: from={frm!r}, to={to!r}.",
                )
            )
        nodes[frm]["outgoing_edge_ids"].append(eid)
        nodes[to]["incoming_edge_ids"].append(eid)

    return Ok((nodes, edges))


__all__ = [
    "ProposalPatch",
    "RecoveryReport",
    "SnapshotManifest",
    "apply_patch_with_endpoint_sync",
    "compute_patch_payload_digest",
    "compute_snapshot_etag",
]
