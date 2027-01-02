"""Pure domain services (no I/O, no external libraries)."""

from __future__ import annotations

from dataclasses import dataclass
import re

from .entities import ClaimRecord, EdgeRecord

_PATH_LIKE_RE = re.compile(r"^([A-Za-z0-9_./\-]+)(?:#([^\s()]+))?(?:\s+\((.+)\))?$")
_CLAIM_ID_RE = re.compile(r"\b(?:DER|OWE|IMG|TFQ|LGGR)-[A-Za-z0-9_\-]+\b")


@dataclass(frozen=True)
class NormalizedRef:
    resolved_path: str | None
    fragment: str | None
    annotation: str | None


def normalize_evidence_reference(raw: str) -> NormalizedRef:
    """Split a raw DAG evidence string into (resolved_path, fragment, annotation).

    Handles:
      - plain paths: 'fm/lean/PrimitiveDifference.lean'
      - anchored paths: 'dag/derivations/foo.md#section-1'
      - annotated paths: 'code/rust/.../foo.rs#sym (counterexample note)'
      - prose notes (no slash): returns resolved_path=None, annotation=raw
    """
    text = raw.strip()
    if not text or "\n" in text or "\r" in text or "/" not in text:
        return NormalizedRef(resolved_path=None, fragment=None, annotation=text or None)
    match = _PATH_LIKE_RE.match(text)
    if match:
        path_part = match.group(1).strip()
        if "/" in path_part:
            return NormalizedRef(
                resolved_path=path_part,
                fragment=match.group(2),
                annotation=match.group(3),
            )
    head, sep, tail = text.partition(" ")
    if "/" in head:
        path_only, _, frag = head.partition("#")
        return NormalizedRef(
            resolved_path=path_only,
            fragment=frag or None,
            annotation=tail.strip(" ()") if sep else None,
        )
    return NormalizedRef(resolved_path=None, fragment=None, annotation=text)


def extract_referenced_claim_ids(text: str) -> tuple[str, ...]:
    """Extract sorted unique claim IDs (DER-*, OWE-*, IMG-*, TFQ-*, LGGR-*) from prose."""
    return tuple(sorted(set(_CLAIM_ID_RE.findall(text))))


@dataclass(frozen=True)
class ObligationHit:
    check_kind: str
    target_id: str
    hop_depth: int
    edge_kind: str
    is_open_obligation: bool


def compute_incoming_depth_2(
    target_claim_id: str,
    claims_by_id: dict[str, ClaimRecord],
    edges: tuple[EdgeRecord, ...],
    include_motivation_edges: bool = False,
) -> tuple[ObligationHit, ...]:
    """Pure cycle-safe depth-2 incoming dependency traversal for off-path claims."""
    incoming: dict[str, list[EdgeRecord]] = {}
    for edge in edges:
        if not include_motivation_edges and not edge.is_deductive:
            continue
        incoming.setdefault(edge.to_id, []).append(edge)

    found: dict[str, tuple[int, str]] = {}
    hop1_ids: list[str] = []
    for edge in incoming.get(target_claim_id, []):
        if edge.from_id == target_claim_id:
            continue
        prev = found.get(edge.from_id)
        if prev is None or (1, edge.kind) < prev:
            found[edge.from_id] = (1, edge.kind)
            hop1_ids.append(edge.from_id)

    for h1 in hop1_ids:
        for edge in incoming.get(h1, []):
            if edge.from_id in (target_claim_id, h1):
                continue
            prev = found.get(edge.from_id)
            if prev is None or (2, edge.kind) < prev:
                found[edge.from_id] = (2, edge.kind)

    hits: list[ObligationHit] = []
    for node_id, (depth, kind) in found.items():
        claim = claims_by_id.get(node_id)
        if claim is None:
            continue
        hits.append(
            ObligationHit(
                check_kind="incoming_depth_2",
                target_id=node_id,
                hop_depth=depth,
                edge_kind=kind,
                is_open_obligation=claim.is_open_obligation,
            )
        )
    hits.sort(key=lambda h: (not h.is_open_obligation, h.hop_depth, h.target_id))
    return tuple(hits)
