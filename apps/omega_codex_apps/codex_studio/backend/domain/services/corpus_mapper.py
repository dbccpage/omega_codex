"""Pure deterministic mapper converting derivation_dag.json and atlas descriptors to 6NF."""

from __future__ import annotations

import hashlib
import json
from collections.abc import Mapping, Sequence

from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.models import (
    AtlasFileDescriptor,
    BucketCode,
    ClosureInput,
    CorpusArtifactRecord,
    CorpusEdgeRecord,
    CorpusNodeRecord,
    CorpusObligationRecord,
    CorpusProofAnchorRecord,
    CorpusSnapshot,
    CorpusTermLinkRecord,
    CorpusTermRecord,
    DagId,
    EdgeKind,
    ReadinessColor,
    Sha256Digest,
    SourceBucket,
    StageKey,
    StatusDetail,
)
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.rop import (
    Err,
    Ok,
    Refusal,
    Result,
    StudioErrorCode,
)
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.services.closure_hasher import (
    compute_transitive_closures,
)

_LAYER_TO_STAGE: dict[str, StageKey] = {
    "0_HOST_AND_ADMISSIONS": StageKey.S01_FLOOR,
    "1_MINIMAL_CHAIN_CORE": StageKey.S01_FLOOR,
    "1_PRE_SEAL_MARK_AND_TORSOR": StageKey.S02_DISTINCTION,
    "2_MINIMAL_CHAIN_CORE": StageKey.S02_DISTINCTION,
    "2_SEAL_AND_ZERO_EQUIVALENCE": StageKey.S03_OPERATIONS,
    "2_SYMMETRY_QUOTIENT_AND_LOGIC": StageKey.S03_OPERATIONS,
    "3_FINITE_OBSTRUCTION_AND_GAUGE": StageKey.S08_GAUGE_SYMMETRY,
    "3_POST_SEAL_SEPARATION_AND_RETENTION": StageKey.S04_STABILIZATION,
    "4_LOCAL_GLOBAL_AND_L1_GEOMETRY": StageKey.S06_GEOMETRY_METRIC,
    "5_INTERNAL_METATHEORY": StageKey.S05_INFORMATION,
    "6_OWED_BRIDGES": StageKey.X02_OPEN_OBLIGATIONS,
    "6_WDP_CANONICAL_CHAPTER": StageKey.S09_FINITE_PHYSICS_QUANTUM,
    "6_WDP_CANONICAL_REPLAY_AND_BRIDGE": StageKey.S07_DYNAMICS_ACTION,
    "7_IMAGINED_COSMOS_EXTENSION": StageKey.S11_COSMOS_HORIZON,
    "8_ONE_WAY_OF_SEEING_SEAM": StageKey.S10_RELATIVITY_CAUSAL,
    "9_COMPUTATION_AND_COMPLEXITY": StageKey.S05_INFORMATION,
    "9_INFORMATION_EVALUATOR_DEFECTS": StageKey.X03_COUNTERS,
}

_STATUS_TO_READINESS_AND_BUCKET: dict[StatusDetail, tuple[ReadinessColor, BucketCode]] = {
    StatusDetail.LEAN4_VERIFIED: (ReadinessColor.GREEN, BucketCode.C1),
    StatusDetail.LEAN4_AND_RUST_VERIFIED: (ReadinessColor.GREEN, BucketCode.C1),
    StatusDetail.RUST_VERIFIED: (ReadinessColor.GREEN, BucketCode.C2),
    StatusDetail.LEAN4_VERIFIED_WITH_RUST_ARTIFACT_CHECKS: (ReadinessColor.GREEN, BucketCode.C1),
    StatusDetail.DISCHARGED_PROOF_OBLIGATION: (ReadinessColor.GREEN, BucketCode.B1),
    StatusDetail.SUPPLIED_HOST_TERMS: (ReadinessColor.GREEN, BucketCode.A3),
    StatusDetail.DERIVED_CONDITIONALLY: (ReadinessColor.YELLOW, BucketCode.B2),
    StatusDetail.ARCHIVED_UNREPLAYED_PAPER: (ReadinessColor.YELLOW, BucketCode.D2),
    StatusDetail.UNFREEZING_CHOICE: (ReadinessColor.YELLOW, BucketCode.A2),
    StatusDetail.OPEN_PROOF_OBLIGATION: (ReadinessColor.GRAY, BucketCode.D1),
    StatusDetail.PRICED_PROOF_OBLIGATION: (ReadinessColor.GRAY, BucketCode.D1),
    StatusDetail.PLANNED_STAGE: (ReadinessColor.GRAY, BucketCode.U1),
    StatusDetail.UNRECONSTRUCTED_EMPIRICAL_WORKFLOW: (ReadinessColor.GRAY, BucketCode.D2),
}

_OBLIGATION_PRIORITY: dict[StatusDetail, int] = {
    StatusDetail.OPEN_PROOF_OBLIGATION: 1,
    StatusDetail.PRICED_PROOF_OBLIGATION: 1,
    StatusDetail.UNRECONSTRUCTED_EMPIRICAL_WORKFLOW: 2,
    StatusDetail.PLANNED_STAGE: 3,
    StatusDetail.ARCHIVED_UNREPLAYED_PAPER: 3,
}

_EDGE_KIND_MAP: dict[str, EdgeKind] = {
    "supplies_terms": EdgeKind.SUPPLIES_TERMS,
    "motivates_bridge": EdgeKind.MOTIVATES_BRIDGE,
    "extends_to": EdgeKind.EXTENDS_TO,
    "derives": EdgeKind.DERIVES,
    "proves": EdgeKind.PROVES,
    "refines": EdgeKind.REFINES,
    "obstructs": EdgeKind.OBSTRUCTS,
    "next_in_spine": EdgeKind.NEXT_IN_SPINE,
    "cites": EdgeKind.CITES,
}


def _sha256_canonical(obj: object) -> Sha256Digest:
    raw = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    return Sha256Digest(hashlib.sha256(raw).hexdigest())


def _valid_text(value: object) -> bool:
    return (
        isinstance(value, str)
        and "\0" not in value
        and not any(0xD800 <= ord(ch) <= 0xDFFF for ch in value)
    )


def _resolve_stage_key(layer: str) -> StageKey:
    mapped = _LAYER_TO_STAGE.get(layer)
    if mapped is not None:
        return mapped
    return StageKey.X04_INTAKE


def build_corpus_snapshot(
    raw_dag: Mapping[str, object],
    atlas_files: Sequence[AtlasFileDescriptor],
    toolchain_sha256: str,
) -> Result[CorpusSnapshot, Refusal]:
    """Validate and normalize raw derivation_dag JSON + atlas descriptors into 6NF tuples."""
    tc_res = Sha256Digest.parse(toolchain_sha256)
    if isinstance(tc_res, Err):
        return Err(tc_res.error)
    toolchain_digest = tc_res.unwrap()

    raw_nodes = raw_dag.get("nodes")
    raw_edges = raw_dag.get("edges")
    raw_terms_catalog = raw_dag.get("terms_catalog")
    if not isinstance(raw_nodes, list) or not isinstance(raw_edges, list) or not isinstance(
        raw_terms_catalog, Mapping
    ):
        return Err(
            Refusal(
                StudioErrorCode.INVALID_CORPUS_PAYLOAD,
                "raw_dag must contain list 'nodes', list 'edges', and mapping 'terms_catalog'",
            )
        )

    terms: list[CorpusTermRecord] = []
    for term_id, definer in raw_terms_catalog.items():
        if not _valid_text(term_id) or not term_id.strip():
            return Err(Refusal(StudioErrorCode.INVALID_CORPUS_PAYLOAD, "Invalid terms_catalog key"))
        definer_res = DagId.parse(definer)
        if isinstance(definer_res, Err):
            return Err(definer_res.error)
        terms.append(CorpusTermRecord(term_id=term_id, defining_dag_id=definer_res.unwrap().value))
    known_term_ids = {term.term_id for term in terms}

    nodes: list[CorpusNodeRecord] = []
    seen_dag_ids: set[str] = set()
    term_links_set: set[tuple[str, str, str]] = set()
    obligations: list[CorpusObligationRecord] = []
    proof_anchors: list[CorpusProofAnchorRecord] = []
    closure_inputs: dict[str, ClosureInput] = {}
    node_content_hashes: dict[str, Sha256Digest] = {}
    node_holds_on: dict[str, tuple[str, ...]] = {}
    node_defines_terms: dict[str, tuple[str, ...]] = {}
    node_hash_sources: dict[str, dict[str, object]] = {}

    for raw_node in raw_nodes:
        if not isinstance(raw_node, Mapping):
            return Err(Refusal(StudioErrorCode.INVALID_CORPUS_PAYLOAD, "Each node entry must be a mapping"))

        id_res = DagId.parse(raw_node.get("id"))
        if isinstance(id_res, Err):
            return Err(id_res.error)
        dag_id = id_res.unwrap().value
        if dag_id in seen_dag_ids:
            return Err(
                Refusal(StudioErrorCode.INVALID_CORPUS_PAYLOAD, f"Duplicate dag_id: {dag_id!r}", subject=dag_id)
            )
        seen_dag_ids.add(dag_id)

        raw_bucket = raw_node.get("bucket")
        try:
            source_bucket = SourceBucket(raw_bucket)
        except ValueError:
            return Err(
                Refusal(
                    StudioErrorCode.UNKNOWN_SOURCE_BUCKET,
                    f"Unknown source bucket {raw_bucket!r} on {dag_id!r}",
                    subject=dag_id,
                )
            )

        raw_status = raw_node.get("status_detail")
        try:
            status_detail = StatusDetail(raw_status)
        except ValueError:
            return Err(
                Refusal(
                    StudioErrorCode.UNKNOWN_STATUS_DETAIL,
                    f"Unknown status_detail {raw_status!r} on {dag_id!r}",
                    subject=dag_id,
                )
            )

        text_keys = ("title", "statement", "code", "layer")
        node_text = [raw_node.get(key) for key in text_keys]
        if any(not _valid_text(value) or not value.strip() for value in node_text):
            return Err(
                Refusal(
                    StudioErrorCode.INVALID_CORPUS_PAYLOAD,
                    f"Node {dag_id!r} requires non-empty text for title, statement, code and layer",
                    subject=dag_id,
                )
            )
        title, statement, node_code, source_layer = (value.strip() for value in node_text)

        stage_key = _resolve_stage_key(source_layer)
        readiness_color, bucket_code = _STATUS_TO_READINESS_AND_BUCKET[status_detail]
        if source_bucket is SourceBucket.IMAGINED and bucket_code is BucketCode.U1:
            bucket_code = BucketCode.D2

        nodes.append(
            CorpusNodeRecord(
                dag_id=dag_id,
                node_code=node_code,
                title=title,
                statement=statement,
                stage_key=stage_key,
                source_layer=source_layer,
                bucket_code=bucket_code,
                source_bucket=source_bucket,
                status_detail=status_detail,
                readiness_color=readiness_color,
                rationale=f"{source_bucket.value}: {status_detail.value}",
            )
        )

        holds_list_raw = raw_node.get("holds_on")
        defines_list_raw = raw_node.get("defines_terms")
        if defines_list_raw is None:
            defines_list_raw = []
        for field, values in (("holds_on", holds_list_raw), ("defines_terms", defines_list_raw)):
            if not isinstance(values, list) or any(not _valid_text(value) for value in values):
                return Err(
                    Refusal(
                        StudioErrorCode.INVALID_CORPUS_PAYLOAD,
                        f"{field} must be a list of strings on {dag_id!r}",
                        subject=dag_id,
                    )
                )

        holds_clean: list[str] = []
        for tid in holds_list_raw:
            if tid not in known_term_ids:
                return Err(
                    Refusal(
                        StudioErrorCode.UNKNOWN_TERM_REFERENCE,
                        f"Node {dag_id!r} holds unknown term {tid!r}",
                        subject=dag_id,
                        details=(("term_id", tid),),
                    )
                )
            holds_clean.append(tid)
            term_links_set.add((dag_id, tid, "holds_on"))

        defines_clean: list[str] = []
        for tid in defines_list_raw:
            if tid not in known_term_ids:
                return Err(
                    Refusal(
                        StudioErrorCode.UNKNOWN_TERM_REFERENCE,
                        f"Node {dag_id!r} defines unknown term {tid!r}",
                        subject=dag_id,
                        details=(("term_id", tid),),
                    )
                )
            defines_clean.append(tid)
            term_links_set.add((dag_id, tid, "supplies_terms"))

        node_holds_on[dag_id] = tuple(sorted(set(holds_clean)))
        node_defines_terms[dag_id] = tuple(sorted(set(defines_clean)))

        if status_detail in _OBLIGATION_PRIORITY:
            obligations.append(
                CorpusObligationRecord(
                    obligation_id=f"obl:{dag_id}",
                    dag_id=dag_id,
                    deficit_kind=status_detail.value,
                    blocking_reason=f"{node_code}: {title}",
                    priority_rank=_OBLIGATION_PRIORITY[status_detail],
                )
            )

        artifacts_raw = raw_node.get("artifacts", {})
        if not isinstance(artifacts_raw, dict) or any(
            not _valid_text(key)
            or not (
                value is None
                or _valid_text(value)
                or (isinstance(value, list) and all(_valid_text(item) for item in value))
            )
            for key, value in artifacts_raw.items()
        ):
            return Err(
                Refusal(
                    StudioErrorCode.INVALID_CORPUS_PAYLOAD,
                    f"Invalid artifacts object on {dag_id!r}",
                    subject=dag_id,
                )
            )

        anchors: set[tuple[str, str]] = set()
        for anchor_kind, fields in (
            ("lean4", ("lean_module", "lean_file", "lean_files", "lean_theorems")),
            ("rust", ("rust_module", "rust_modules", "rust_checks", "rust_diagnostics", "rust_adapters")),
        ):
            for field in fields:
                values = artifacts_raw.get(field)
                if isinstance(values, str):
                    values = [values]
                if values:
                    anchors.update((anchor_kind, value.strip()) for value in values if value.strip())
                legacy = raw_node.get(field)
                if legacy is None:
                    continue
                valid = _valid_text(legacy) or (
                    field == "lean_theorems"
                    and isinstance(legacy, list)
                    and all(_valid_text(value) for value in legacy)
                )
                if not valid:
                    return Err(
                        Refusal(
                            StudioErrorCode.INVALID_CORPUS_PAYLOAD,
                            f"Invalid top-level {field} on {dag_id!r}",
                            subject=dag_id,
                        )
                    )
                values = [legacy] if isinstance(legacy, str) else legacy
                anchors.update((anchor_kind, value.strip()) for value in values if value.strip())

        proof_anchors.extend(
            CorpusProofAnchorRecord(
                anchor_id=f"{dag_id}:{anchor_kind}:{target_ref}",
                dag_id=dag_id,
                anchor_kind=anchor_kind,
                target_ref=target_ref,
                locator_sha256=_sha256_canonical([anchor_kind, target_ref]),
            )
            for anchor_kind, target_ref in sorted(anchors)
        )
        node_hash_sources[dag_id] = {
            "dag_id": dag_id,
            "title": title,
            "statement": statement,
            "status_detail": status_detail.value,
            "artifacts": artifacts_raw,
            "proof_anchors": sorted(anchors),
            "defines_terms": list(node_defines_terms[dag_id]),
        }

    for term in terms:
        if term.defining_dag_id not in seen_dag_ids:
            return Err(
                Refusal(
                    StudioErrorCode.INVALID_CORPUS_PAYLOAD,
                    f"Term {term.term_id!r} names missing definer {term.defining_dag_id!r}",
                    subject=term.term_id,
                )
            )

    # Hash only the terms this node declares, holds, or is recorded as defining.
    # Explicit derives, supplies_terms, and proves edges still propagate a
    # definer's change. Catalog membership does not add a dependency edge:
    # a self-defined term would otherwise become a parent of itself.
    owners = {term.term_id: term.defining_dag_id for term in terms}
    catalog_terms_by_definer: dict[str, set[str]] = {dag_id: set() for dag_id in seen_dag_ids}
    for term in terms:
        catalog_terms_by_definer[term.defining_dag_id].add(term.term_id)
    for dag_id, source in node_hash_sources.items():
        relevant = (
            set(node_defines_terms[dag_id])
            | set(node_holds_on[dag_id])
            | catalog_terms_by_definer[dag_id]
        )
        source["term_definitions"] = [
            [term_id, owners[term_id]] for term_id in sorted(relevant)
        ]
        node_content_hashes[dag_id] = _sha256_canonical(source)

    edges_set: set[tuple[str, str, EdgeKind]] = set()
    closure_parents: dict[str, list[str]] = {n.dag_id: [] for n in nodes}
    for raw_edge in raw_edges:
        if not isinstance(raw_edge, Mapping):
            return Err(Refusal(StudioErrorCode.INVALID_CORPUS_PAYLOAD, "Each edge entry must be a mapping"))
        parent_id = raw_edge.get("from")
        child_id = raw_edge.get("to")
        if (
            not isinstance(parent_id, str)
            or not isinstance(child_id, str)
            or parent_id not in seen_dag_ids
            or child_id not in seen_dag_ids
        ):
            return Err(
                Refusal(
                    StudioErrorCode.DANGLING_EDGE,
                    f"Dangling edge from {parent_id!r} to {child_id!r}",
                    subject=f"{parent_id}->{child_id}",
                )
            )
        if parent_id == child_id:
            return Err(
                Refusal(
                    StudioErrorCode.INVALID_CORPUS_PAYLOAD,
                    f"Self-loop edge on {parent_id!r}",
                    subject=parent_id,
                )
            )
        raw_kind = raw_edge.get("kind")
        edge_kind = _EDGE_KIND_MAP.get(raw_kind) if isinstance(raw_kind, str) else None
        if edge_kind is None:
            return Err(
                Refusal(
                    StudioErrorCode.INVALID_EDGE_KIND,
                    f"Unknown edge kind {raw_kind!r} on {parent_id} -> {child_id}",
                    subject=repr(raw_kind),
                )
            )
        edges_set.add((parent_id, child_id, edge_kind))
        if edge_kind in (EdgeKind.DERIVES, EdgeKind.SUPPLIES_TERMS, EdgeKind.PROVES):
            closure_parents[child_id].append(f"dag:{parent_id}")

    for n in nodes:
        aid = f"dag:{n.dag_id}"
        closure_inputs[aid] = ClosureInput(
            artifact_id=aid,
            content_sha256=node_content_hashes[n.dag_id],
            parent_artifact_ids=tuple(sorted(set(closure_parents[n.dag_id]))),
            term_ids=node_holds_on[n.dag_id],
        )

    closures_res = compute_transitive_closures(closure_inputs, toolchain_digest.value)
    if isinstance(closures_res, Err):
        return Err(closures_res.error)
    closures = closures_res.unwrap()

    artifacts = tuple(
        CorpusArtifactRecord(
            artifact_id=f"dag:{n.dag_id}",
            dag_id=n.dag_id,
            artifact_kind="dag_node_bundle",
            content_sha256=closures[f"dag:{n.dag_id}"].content_sha256,
            closure_sha256=closures[f"dag:{n.dag_id}"].closure_sha256,
            toolchain_sha256=toolchain_digest,
        )
        for n in sorted(nodes, key=lambda r: r.dag_id)
    )

    sorted_nodes = tuple(sorted(nodes, key=lambda r: r.dag_id))
    sorted_edges = tuple(
        CorpusEdgeRecord(parent_dag_id=p, child_dag_id=c, edge_kind=k)
        for (p, c, k) in sorted(edges_set, key=lambda t: (t[0], t[1], t[2].value))
    )
    sorted_terms = tuple(sorted(terms, key=lambda r: r.term_id))
    sorted_term_links = tuple(
        CorpusTermLinkRecord(dag_id=d, term_id=t, role_kind=rk)
        for (d, t, rk) in sorted(term_links_set)
    )
    sorted_obligations = tuple(sorted(obligations, key=lambda r: r.obligation_id))
    sorted_anchors = tuple(sorted(proof_anchors, key=lambda r: r.anchor_id))
    sorted_atlas = tuple(sorted(atlas_files, key=lambda r: r.rel_path))

    return Ok(
        CorpusSnapshot(
            toolchain_sha256=toolchain_digest,
            nodes=sorted_nodes,
            edges=sorted_edges,
            terms=sorted_terms,
            term_links=sorted_term_links,
            obligations=sorted_obligations,
            proof_anchors=sorted_anchors,
            artifacts=artifacts,
            atlas_documents=sorted_atlas,
        )
    )
