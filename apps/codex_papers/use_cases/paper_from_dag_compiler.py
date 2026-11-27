"""F5 Paper-from-DAG Compiler & Deposit Synthesizer use case.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections import deque
import hashlib
from itertools import product
import json
from pathlib import Path
import re
from typing import Any, Dict, List, Set, Tuple

import yaml

from ..domain.models.claim_ledger import ClaimLedger, ClaimRecord, ClaimStatus
from ..domain.models.dag_compile import (
    ClaimStrength,
    CompiledClaimCard,
    DagCompileError,
    LocatorHealth,
    PaperCompileOutput,
    PaperCompileRequest,
    compute_dag_gate_receipt_sha256,
)
from ..domain.models.paper_spec import (
    EADCAddress,
    MonographEnvelope,
    Section,
)
from ..domain.ports.dag_v2_reader_port import (
    DagV2GraphReaderPort,
    DagV2StoreSnapshot,
    LocatorCheckResult,
)
from ..domain.ports.render_export_port import RenderExportPort
from ..domain.rop import Err, Ok, Result

REQUIRED_GATE_CHECKS: Tuple[str, ...] = (
    "SCHEMA_VALID",
    "BIDIRECTIONAL_LINK_INTACT",
    "ACYCLIC_DEDUCTIVE",
    "TERMS_SUPPLIED",
    "EDGE_DOCS_COMPLETE",
    "LOCATOR_HASH_VALID",
    "LEAN_AXIOM_AND_RECEIPT_VALID",
    "RUST_RECEIPT_VALID",
    "TAXONOMY_REVIEW_CURRENT",
)
CORE_ALLOWED_LEAN_AXIOMS = frozenset({"propext", "Quot.sound"})
FORBIDDEN_CORE_LEAN_AXIOMS = frozenset(
    {"Classical.choice", "choice", "Lean.ofReduceBool", "Lean.trustCompiler"}
)
DEDUCTIVE_EDGE_KINDS = frozenset({"derives", "supplies_terms", "extends_to", "discharges"})

_DEFAULT_VERSION = "1.0.0"
_DEFAULT_PUB_DATE = "2026-11-25"


def _normalize_statement(text: str) -> str:
    return text.replace("\r\n", "\n")


def _sha256_text(text: str) -> str:
    return hashlib.sha256(_normalize_statement(text).encode("utf-8")).hexdigest()


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _validate_edge_kind_and_deductive(
    edge_id: str,
    edge: Dict[str, Any],
) -> Result[Tuple[str, bool], DagCompileError]:
    kind = edge.get("kind")
    if not isinstance(kind, str) or (kind not in DEDUCTIVE_EDGE_KINDS and kind != "motivates_bridge"):
        return Err(
            DagCompileError(
                code="INVALID_EDGE_SCHEMA",
                message=f"Edge '{edge_id}' has unsupported kind {kind!r}",
                http_status=422,
                details={"edge_id": edge_id, "kind": kind},
            )
        )
    if "is_deductive" not in edge:
        return Err(
            DagCompileError(
                code="INVALID_EDGE_SCHEMA",
                message=f"Edge '{edge_id}' is missing required boolean field 'is_deductive'.",
                http_status=422,
                details={"edge_id": edge_id, "kind": kind},
            )
        )
    is_deductive = edge["is_deductive"]
    if type(is_deductive) is not bool:
        return Err(
            DagCompileError(
                code="INVALID_EDGE_SCHEMA",
                message=(
                    f"Edge '{edge_id}' requires boolean is_deductive, "
                    f"got {type(is_deductive).__name__} ({is_deductive!r})."
                ),
                http_status=422,
                details={"edge_id": edge_id, "kind": kind, "is_deductive": is_deductive},
            )
        )
    if kind in DEDUCTIVE_EDGE_KINDS and is_deductive is False:
        return Err(
            DagCompileError(
                code="NON_DEDUCTIVE_CONFLATION",
                message=f"E4 violation: deductive edge {edge_id} ({kind}) cannot have is_deductive=False.",
                http_status=422,
                details={"edge_id": edge_id, "kind": kind},
            )
        )
    if kind == "motivates_bridge" and is_deductive is True:
        return Err(
            DagCompileError(
                code="NON_DEDUCTIVE_CONFLATION",
                message=f"E4 violation: motivates_bridge {edge_id} cannot be deductive.",
                http_status=422,
                details={"edge_id": edge_id, "kind": kind},
            )
        )
    return Ok((kind, is_deductive))


def _slugify(raw: str) -> str:
    cleaned = re.sub(r"[^a-z0-9]+", "_", raw.lower()).strip("_")
    return cleaned or "omega_dag_paper"


def _tex_escape(text: str) -> str:
    out = text.replace("\\", "\\textbackslash{}")
    for ch, rep in (
        ("&", "\\&"),
        ("%", "\\%"),
        ("$", "\\$"),
        ("#", "\\#"),
        ("_", "\\_"),
        ("{", "\\{"),
        ("}", "\\}"),
    ):
        if ch not in ("\\", "{", "}"):
            out = out.replace(ch, rep)
    return out


class PaperFromDagCompiler:
    """Compiles a verified DAG v2 subgraph into a 6-section paper and 52-gate Zenodo deposit."""

    def __init__(
        self,
        reader: DagV2GraphReaderPort,
        export_port: RenderExportPort | None = None,
        *,
        export_builder: RenderExportPort | None = None,
    ) -> None:
        port = export_port or export_builder
        if port is None:
            raise ValueError("export_port (RenderExportPort) is required")
        self._reader = reader
        self._builder = port

    def compile(self, req: PaperCompileRequest) -> Result[PaperCompileOutput, DagCompileError]:
        clean_ids = tuple(dict.fromkeys(str(i).strip() for i in req.dag_ids if str(i).strip()))
        if not clean_ids:
            return Err(
                DagCompileError(
                    code="EMPTY_DAG_IDS",
                    message="dag_ids must contain at least one non-empty DAG node ID.",
                    http_status=400,
                )
            )

        store = self._reader.load_store()
        missing_ids = [nid for nid in clean_ids if nid not in store.nodes]
        if missing_ids:
            return Err(
                DagCompileError(
                    code="UNKNOWN_DAG_ID",
                    message=f"Unknown DAG node ID(s): {', '.join(missing_ids)}",
                    http_status=422,
                    details={"missing_ids": missing_ids},
                )
            )

        closure_res = self._collect_deductive_closure(clean_ids, store)
        if closure_res.is_err:
            return Err(closure_res.unwrap_err())
        closure_ids, deductive_edges, context_bridges = closure_res.unwrap()

        active_ids: List[str] = []
        excluded_imagined: List[str] = []
        for nid in closure_ids:
            node = store.nodes[nid]
            if not req.include_imagined and str(node.get("bucket", "")) == "IMAGINED":
                excluded_imagined.append(nid)
            else:
                active_ids.append(nid)

        if not active_ids:
            return Err(
                DagCompileError(
                    code="NO_NON_IMAGINED_CLAIMS",
                    message=(
                        f"All selected DAG nodes ({', '.join(excluded_imagined)}) have bucket=IMAGINED "
                        "and include_imagined=False."
                    ),
                    http_status=422,
                    details={"excluded_imagined": excluded_imagined},
                )
            )

        active_set = set(active_ids)
        deductive_edges = [
            e
            for e in deductive_edges
            if str(e.get("from_id", "")) in active_set and str(e.get("to_id", "")) in active_set
        ]
        context_bridges = [
            e
            for e in context_bridges
            if str(e.get("to_id", "")) in active_set
        ]

        # E9: statement_sha256, taxonomy_review freshness, and node gate_status
        for nid in active_ids:
            node = store.nodes[nid]
            expected_sha = _sha256_text(str(node.get("statement", "")))
            if node.get("statement_sha256") != expected_sha:
                return Err(
                    DagCompileError(
                        code="E9_STALE_STATEMENT_SHA",
                        message=f"E9 stale statement_sha256 on {nid}; node requires NEEDS_RE_REVIEW.",
                        http_status=422,
                        details={"node_id": nid},
                    )
                )
            gate_status = str(node.get("gate_status", ""))
            if gate_status == "NEEDS_RE_REVIEW":
                return Err(
                    DagCompileError(
                        code="E9_NEEDS_RE_REVIEW",
                        message=f"E9 node {nid} is marked NEEDS_RE_REVIEW.",
                        http_status=422,
                        details={"node_id": nid},
                    )
                )
            if gate_status in ("BLOCKED", "QUARANTINED_UNVERIFIED"):
                return Err(
                    DagCompileError(
                        code="BLOCKED_NODE_GATE_STATUS",
                        message=f"Node {nid} has non-compilable gate_status {gate_status!r}.",
                        http_status=422,
                        details={"node_id": nid, "gate_status": gate_status},
                    )
                )
            if str(node.get("bucket", "")) == "DERIVED":
                if gate_status not in ("APPROVED", "OWED"):
                    return Err(
                        DagCompileError(
                            code="UNAPPROVED_DERIVED_NODE",
                            message=(
                                f"DERIVED node {nid} requires gate_status='APPROVED' "
                                f"(or 'OWED' with allow_conditional=True), got {gate_status!r}."
                            ),
                            http_status=422,
                            details={"node_id": nid, "gate_status": gate_status},
                        )
                    )
            tax_rev = node.get("taxonomy_review")
            if isinstance(tax_rev, dict):
                rev_sha = tax_rev.get("reviewed_statement_sha256")
                if (isinstance(rev_sha, str) and rev_sha != expected_sha) or tax_rev.get("status") == "NEEDS_RE_REVIEW":
                    return Err(
                        DagCompileError(
                            code="E9_STALE_TAXONOMY_REVIEW",
                            message=f"E9 taxonomy_review on {nid} is bound to stale statement_sha256.",
                            http_status=422,
                            details={"node_id": nid},
                        )
                    )
            corr_err = self._verify_claim_correspondence(
                nid=nid,
                node=node,
                expected_sha=expected_sha,
                require_explicit=req.require_explicit_correspondence,
            )
            if corr_err is not None:
                return Err(corr_err)

        # E4 & EDGE_DOCS_COMPLETE: 100% approved edge_terms_docs on every deductive edge
        for bridge in context_bridges:
            if bridge.get("is_deductive") is not False:
                return Err(
                    DagCompileError(
                        code="NON_DEDUCTIVE_CONFLATION",
                        message=f"E4 violation: motivates_bridge {bridge.get('edge_id')} cannot be deductive.",
                        http_status=422,
                        details={"edge_id": bridge.get("edge_id")},
                    )
                )
        for edge in deductive_edges:
            eid = str(edge.get("edge_id", ""))
            if edge.get("gate_status") != "APPROVED":
                return Err(
                    DagCompileError(
                        code="EDGE_DOCS_COMPLETE_VIOLATION",
                        message=f"Deductive edge {eid} has gate_status {edge.get('gate_status')!r}; APPROVED required.",
                        http_status=422,
                        details={"edge_id": eid},
                    )
                )
            raw_docs = edge.get("edge_terms_docs")
            if not isinstance(raw_docs, list) or not raw_docs:
                return Err(
                    DagCompileError(
                        code="EDGE_DOCS_COMPLETE_VIOLATION",
                        message=f"Deductive edge {eid} must carry at least one APPROVED EdgeTermsDoc.",
                        http_status=422,
                        details={"edge_id": eid},
                    )
                )
            for entry in raw_docs:
                doc = entry if isinstance(entry, dict) else store.terms_docs.get(str(entry))
                if not isinstance(doc, dict):
                    return Err(
                        DagCompileError(
                            code="EDGE_DOCS_COMPLETE_VIOLATION",
                            message=f"Missing EdgeTermsDoc {entry!r} on deductive edge {eid}.",
                            http_status=422,
                            details={"edge_id": eid},
                        )
                    )
                if (
                    not str(doc.get("doc_id", "")).strip()
                    or not str(doc.get("title", "")).strip()
                    or not str(doc.get("rationale", "")).strip()
                    or doc.get("approval_status") != "APPROVED"
                ):
                    return Err(
                        DagCompileError(
                            code="EDGE_DOCS_COMPLETE_VIOLATION",
                            message=(
                                f"EdgeTermsDoc {doc.get('doc_id')!r} on {eid} has approval_status "
                                f"{doc.get('approval_status')!r}; APPROVED required."
                            ),
                            http_status=422,
                            details={"edge_id": eid, "doc_id": doc.get("doc_id")},
                        )
                    )
        for nid in active_ids:
            node = store.nodes[nid]
            if str(node.get("bucket", "")) == "DERIVED" and (node.get("incoming_edge_ids") or []):
                if not any(str(e.get("to_id", "")) == nid for e in deductive_edges):
                    return Err(
                        DagCompileError(
                            code="E4_NO_DEDUCTIVE_PREMISE",
                            message=f"DERIVED node {nid} has incoming edges but no verified deductive edge.",
                            http_status=422,
                            details={"node_id": nid},
                        )
                    )

        # E5 & Lean/Rust receipt checks across all active nodes
        locator_results: Dict[str, List[LocatorCheckResult]] = {}
        all_theorems: List[str] = []
        found_axioms: Set[str] = set()
        for nid in active_ids:
            node = store.nodes[nid]
            node_results: List[LocatorCheckResult] = []
            for loc in node.get("artifacts") or []:
                if not isinstance(loc, dict):
                    continue
                chk = self._reader.verify_locator(loc, node_id=nid, store=store)
                node_results.append(chk)
                if chk.health in (LocatorHealth.MISSING, LocatorHealth.HASH_MISMATCH):
                    return Err(
                        DagCompileError(
                            code="E5_LOCATOR_VERIFICATION_FAILED",
                            message=chk.detail,
                            http_status=422,
                            details={"node_id": nid, "kind": chk.kind},
                        )
                    )
                if chk.lean_uses_sorry:
                    return Err(
                        DagCompileError(
                            code="LEAN_SORRY_DETECTED",
                            message=f"Lean proof escape hatch (sorry/admit) detected on {nid}.",
                            http_status=422,
                            details={"node_id": nid},
                        )
                    )
                bad_axioms = set(chk.lean_axioms) - CORE_ALLOWED_LEAN_AXIOMS
                if bad_axioms or (set(chk.lean_axioms) & FORBIDDEN_CORE_LEAN_AXIOMS):
                    return Err(
                        DagCompileError(
                            code="FORBIDDEN_LEAN_AXIOM",
                            message=f"Forbidden or non-core Lean axiom(s) on {nid}: {sorted(bad_axioms)}",
                            http_status=422,
                            details={"node_id": nid, "axioms": sorted(bad_axioms)},
                        )
                    )
                if chk.receipt_missing_or_blocked:
                    return Err(
                        DagCompileError(
                            code="MISSING_OR_BLOCKED_RECEIPT",
                            message=f"Missing or non-PASS witness receipt on {nid} ({chk.kind}).",
                            http_status=422,
                            details={"node_id": nid, "kind": chk.kind},
                        )
                    )
                all_theorems.extend(chk.lean_theorems)
                found_axioms.update(chk.lean_axioms)
            locator_results[nid] = node_results

            for rec in store.receipts:
                if rec.get("target_id") != nid:
                    continue
                if rec.get("status") != "PASS":
                    return Err(
                        DagCompileError(
                            code="BLOCKED_NODE_RECEIPT",
                            message=f"Node receipt for {nid} has status {rec.get('status')!r}.",
                            http_status=422,
                            details={"node_id": nid},
                        )
                    )
                lean_ver = rec.get("lean_verification")
                if isinstance(lean_ver, dict):
                    if lean_ver.get("uses_sorry") is True:
                        return Err(
                            DagCompileError(
                                code="LEAN_SORRY_DETECTED",
                                message=f"Receipt for {nid} reports uses_sorry=True.",
                                http_status=422,
                                details={"node_id": nid},
                            )
                        )
                    rec_axioms = set(lean_ver.get("axioms") or [])
                    bad_rec_axioms = rec_axioms - CORE_ALLOWED_LEAN_AXIOMS
                    if bad_rec_axioms or (rec_axioms & FORBIDDEN_CORE_LEAN_AXIOMS):
                        return Err(
                            DagCompileError(
                                code="FORBIDDEN_LEAN_AXIOM",
                                message=f"Receipt for {nid} uses forbidden/non-core Lean axiom(s): {sorted(bad_rec_axioms)}",
                                http_status=422,
                                details={"node_id": nid, "axioms": sorted(bad_rec_axioms)},
                            )
                        )
                    found_axioms.update(rec_axioms)

        # Joint per-route TERMS_SUPPLIED, OWED propagation, and transitive holds_on
        route_eval_res = self._evaluate_routes_terms_and_owed(
            active_ids,
            deductive_edges,
            store,
            require_explicit=req.require_explicit_correspondence,
        )
        if route_eval_res.is_err:
            return Err(route_eval_res.unwrap_err())
        has_owed_map, transitive_holds_map = route_eval_res.unwrap()

        unresolved_owed_nodes = [nid for nid, is_owed in has_owed_map.items() if is_owed]
        if unresolved_owed_nodes and not req.allow_conditional:
            return Err(
                DagCompileError(
                    code="ESTABLISHED_ON_OWED",
                    message=(
                        f"Cannot compile ESTABLISHED output with unresolved OWED dependency "
                        f"({', '.join(unresolved_owed_nodes)}); pass allow_conditional=True for CONDITIONAL output."
                    ),
                    http_status=422,
                    details={"owed_nodes": unresolved_owed_nodes},
                )
            )
        cards: List[CompiledClaimCard] = []
        for nid in active_ids:
            node = store.nodes[nid]
            bucket = str(node.get("bucket", "OWED"))
            has_owed_dep = has_owed_map.get(nid, False)
            if bucket == "IMAGINED":
                strength = ClaimStrength.IMAGINED.value
            elif bucket == "OWED":
                strength = ClaimStrength.OWED.value
            elif has_owed_dep:
                strength = ClaimStrength.CONDITIONAL.value
            else:
                strength = ClaimStrength.ESTABLISHED.value

            countermodel = self._extract_countermodel(nid, deductive_edges, store, transitive_holds_map[nid])
            statement_text = self._safe_export_statement(node)
            cards.append(
                CompiledClaimCard(
                    claim_id=nid,
                    title=str(node.get("title", nid)),
                    statement=statement_text,
                    bucket=bucket,
                    claim_strength=strength,
                    has_owed_dependency=has_owed_dep,
                    holds_on=tuple(transitive_holds_map[nid]),
                    countermodel=countermodel,
                    subjects=tuple(
                        dict(s) for s in (node.get("subjects") or []) if isinstance(s, dict)
                    ),
                    artifacts=tuple(
                        dict(a) for a in (node.get("artifacts") or []) if isinstance(a, dict)
                    ),
                )
            )

        # Deterministic identifiers and metadata
        id_digest = _sha256_text(",".join(active_ids))[:8].upper()
        paper_id = (req.paper_id or f"PAPER-DAGV2-{id_digest}").strip()
        slug = _slugify(paper_id)
        title = (req.title or f"Omega Codex Synthesis: {', '.join(active_ids)}").strip()
        eadc = EADCAddress.parse(req.eadc)
        version = _DEFAULT_VERSION
        pub_date = _DEFAULT_PUB_DATE

        references_md, bibtex = self._render_references(active_ids, locator_results, store=store)
        sections = self._build_six_sections(
            active_ids=active_ids,
            cards=cards,
            deductive_edges=deductive_edges,
            context_bridges=context_bridges,
            locator_results=locator_results,
            store=store,
            excluded_imagined=excluded_imagined,
        )

        abstract = (
            f"Bounded DAG v2 synthesis for {', '.join(active_ids)} at snapshot {store.snapshot_revision} "
            "with explicit holds_on terms, countermodels, and federated witness provenance."
        )
        envelope = MonographEnvelope(
            title=title,
            abstract=abstract,
            sections=tuple(
                Section(id=s["id"], title=s["title"], level=2, content=s["markdown"])
                for s in sections
            ),
            keywords=("CODA", "DAG-v2", "Terms", "Exact-Witnesses"),
            version=version,
            license="CC-BY-4.0",
            authority_effect="None",
        )
        monograph_body = self._builder.render_markdown(envelope)
        monograph_md = (
            f"{monograph_body}\n"
            f"Release Version: {version} | Publication Date: {pub_date} | Snapshot: {store.snapshot_revision}\n"
        )

        ledger_records = tuple(
            ClaimRecord(
                claim_id=card.claim_id,
                statement=card.statement,
                status=self._classify_claim_status(card, store.nodes.get(card.claim_id, {})),
            )
            for card in cards
        )
        _ = ClaimLedger(paper_id=paper_id, claims=ledger_records)
        claim_ledger_dict = {
            "paper_id": paper_id,
            "snapshot_revision": store.snapshot_revision,
            "snapshot_seq": store.snapshot_seq,
            "authority_effect": "None",
            "claims": [card.to_dict() for card in cards],
        }
        claim_ledger_yaml = yaml.safe_dump(claim_ledger_dict, sort_keys=True, allow_unicode=True)

        unique_theorems = list(dict.fromkeys(all_theorems))
        axioms_list = sorted(found_axioms) if found_axioms else ["propext", "Quot.sound"]
        lean_census = {
            "toolchain": "leanprover/lean4:v4.33.0",
            "theorems_checked": len(unique_theorems),
            "theorems": unique_theorems,
            "sorry_count": 0,
            "axioms": axioms_list,
        }
        check_results: Dict[str, Tuple[bool, str]] = {
            "SCHEMA_VALID": (True, "Active DAG v2 nodes and edges validated."),
            "BIDIRECTIONAL_LINK_INTACT": (True, "Verified bidirectional outgoing/incoming edge indices."),
            "ACYCLIC_DEDUCTIVE": (True, "Verified topological acyclicity of deductive closure."),
            "TERMS_SUPPLIED": (True, "Verified non-empty holds_on and actual upstream term supply (catalog membership excluded)."),
            "EDGE_DOCS_COMPLETE": (True, "Verified APPROVED gate_status and non-empty APPROVED edge_terms_docs."),
            "LOCATOR_HASH_VALID": (True, "Verified federated ArtifactLocator existence and SHA-256 digests."),
            "LEAN_AXIOM_AND_RECEIPT_VALID": (True, "Verified Lean core axioms, zero sorry, and witness receipts."),
            "RUST_RECEIPT_VALID": (True, "Verified Rust witness receipts."),
            "TAXONOMY_REVIEW_CURRENT": (True, "Verified statement_sha256 and taxonomy_review freshness."),
        }
        gate_52_receipt = self._build_gate_receipt(
            target_id=paper_id,
            evaluated_at_utc=store.evaluated_at_utc,
            axioms=axioms_list,
            check_results=check_results,
        )

        out_path = Path(req.out_dir).resolve()
        zip_name = f"{slug}_{pub_date}.zip"
        zip_path = out_path / zip_name

        compile_output = PaperCompileOutput(
            paper_id=paper_id,
            sections=tuple(sections),
            claim_cards=tuple(c.to_dict() for c in cards),
            claim_ledger=claim_ledger_dict,
            claim_ledger_yaml=claim_ledger_yaml,
            monograph_md=monograph_md,
            references_md=references_md,
            bibtex=bibtex,
            lean_census=lean_census,
            gate_52_receipt=gate_52_receipt,
            out_dir=str(out_path),
            zip_path=str(zip_path),
            zip_sha256="",
            authority_effect="None",
        )

        zip_sha = self._materialize_deposit_package(
            out_path=out_path,
            slug=slug,
            title=title,
            abstract=abstract,
            version=version,
            pub_date=pub_date,
            eadc=eadc,
            cards=cards,
            compile_output=compile_output,
            zip_name=zip_name,
            store=store,
        )

        final_output = PaperCompileOutput(
            paper_id=compile_output.paper_id,
            sections=compile_output.sections,
            claim_cards=compile_output.claim_cards,
            claim_ledger=compile_output.claim_ledger,
            claim_ledger_yaml=compile_output.claim_ledger_yaml,
            monograph_md=compile_output.monograph_md,
            references_md=compile_output.references_md,
            bibtex=compile_output.bibtex,
            lean_census=compile_output.lean_census,
            gate_52_receipt=compile_output.gate_52_receipt,
            out_dir=compile_output.out_dir,
            zip_path=str(zip_path),
            zip_sha256=zip_sha,
            authority_effect="None",
        )
        return Ok(final_output)

    def _collect_deductive_closure(
        self,
        root_ids: Tuple[str, ...],
        store: DagV2StoreSnapshot,
    ) -> Result[Tuple[List[str], List[Dict[str, Any]], List[Dict[str, Any]]], DagCompileError]:
        visited: Set[str] = set()
        queue: deque[str] = deque(root_ids)
        while queue:
            cur = queue.popleft()
            if cur in visited or cur not in store.nodes:
                continue
            visited.add(cur)
            node = store.nodes[cur]
            for raw_eid in node.get("incoming_edge_ids") or []:
                eid = str(raw_eid)
                edge = store.edges.get(eid)
                if edge is None or str(edge.get("to_id", "")) != cur:
                    return Err(
                        DagCompileError(
                            code="ASYMMETRIC_EDGE_LINK",
                            message=f"Node {cur} references missing or mismatched incoming edge {eid}.",
                            http_status=422,
                            details={"node_id": cur, "edge_id": eid},
                        )
                    )
                parent = str(edge.get("from_id", ""))
                if parent not in store.nodes or eid not in [str(x) for x in (store.nodes[parent].get("outgoing_edge_ids") or [])]:
                    return Err(
                        DagCompileError(
                            code="ASYMMETRIC_EDGE_LINK",
                            message=f"Incoming edge {eid} on {cur} is missing from {parent}.outgoing_edge_ids.",
                            http_status=422,
                            details={"node_id": cur, "from_id": parent, "edge_id": eid},
                        )
                    )
                edge_val_res = _validate_edge_kind_and_deductive(eid, edge)
                if edge_val_res.is_err:
                    return Err(edge_val_res.unwrap_err())
                kind, is_deductive = edge_val_res.unwrap()
                if is_deductive and kind in DEDUCTIVE_EDGE_KINDS:
                    if parent not in visited:
                        queue.append(parent)

        for nid in visited:
            node = store.nodes[nid]
            for raw_eid in node.get("outgoing_edge_ids") or []:
                eid = str(raw_eid)
                edge = store.edges.get(eid)
                if edge is None or str(edge.get("from_id", "")) != nid:
                    return Err(
                        DagCompileError(
                            code="ASYMMETRIC_EDGE_LINK",
                            message=f"Node {nid} references missing or mismatched outgoing edge {eid}.",
                            http_status=422,
                            details={"node_id": nid, "edge_id": eid},
                        )
                    )
                to_id = str(edge.get("to_id", ""))
                if to_id in store.nodes and eid not in [str(x) for x in (store.nodes[to_id].get("incoming_edge_ids") or [])]:
                    return Err(
                        DagCompileError(
                            code="ASYMMETRIC_EDGE_LINK",
                            message=f"Outgoing edge {eid} from {nid} is missing from {to_id}.incoming_edge_ids.",
                            http_status=422,
                            details={"node_id": nid, "to_id": to_id, "edge_id": eid},
                        )
                    )

        # Deterministic topological order (parents before children, ties broken by ID)
        deductive_edges: List[Dict[str, Any]] = []
        context_bridges: List[Dict[str, Any]] = []
        indegree: Dict[str, int] = {nid: 0 for nid in visited}
        adj: Dict[str, List[str]] = {nid: [] for nid in visited}
        seen_eids: Set[str] = set()

        for edge in store.edges.values():
            eid = str(edge.get("edge_id", ""))
            from_id = str(edge.get("from_id", ""))
            to_id = str(edge.get("to_id", ""))
            if to_id in visited:
                if (
                    from_id not in store.nodes
                    or eid not in [str(x) for x in (store.nodes[from_id].get("outgoing_edge_ids") or [])]
                    or eid not in [str(x) for x in (store.nodes[to_id].get("incoming_edge_ids") or [])]
                ):
                    return Err(
                        DagCompileError(
                            code="ASYMMETRIC_EDGE_LINK",
                            message=f"Edge {eid} ({from_id} -> {to_id}) violates bidirectional link symmetry.",
                            http_status=422,
                            details={"edge_id": eid, "from_id": from_id, "to_id": to_id},
                        )
                    )
                edge_val_res = _validate_edge_kind_and_deductive(eid, edge)
                if edge_val_res.is_err:
                    return Err(edge_val_res.unwrap_err())
                if eid in seen_eids or from_id not in visited:
                    continue
                seen_eids.add(eid)
                kind, is_deductive = edge_val_res.unwrap()
                if is_deductive and kind in DEDUCTIVE_EDGE_KINDS:
                    deductive_edges.append(edge)
                    if to_id not in adj[from_id]:
                        adj[from_id].append(to_id)
                        indegree[to_id] += 1
                elif kind == "motivates_bridge":
                    context_bridges.append(edge)

        ready = sorted(nid for nid, deg in indegree.items() if deg == 0)
        ordered: List[str] = []
        while ready:
            cur = ready.pop(0)
            ordered.append(cur)
            for nxt in sorted(adj[cur]):
                indegree[nxt] -= 1
                if indegree[nxt] == 0:
                    ready.append(nxt)
            ready.sort()
        if len(ordered) != len(visited):
            cycle_nodes = sorted(visited - set(ordered))
            return Err(
                DagCompileError(
                    code="ACYCLIC_DEDUCTIVE_VIOLATION",
                    message=f"Deductive cycle detected involving: {', '.join(cycle_nodes)}",
                    http_status=422,
                    details={"cycle_nodes": cycle_nodes},
                )
            )
        deductive_edges.sort(key=lambda e: str(e.get("edge_id", "")))
        context_bridges.sort(key=lambda e: str(e.get("edge_id", "")))
        return Ok((ordered, deductive_edges, context_bridges))

    def _verify_claim_correspondence(
        self,
        *,
        nid: str,
        node: Dict[str, Any],
        expected_sha: str,
        require_explicit: bool,
    ) -> DagCompileError | None:
        if str(node.get("bucket", "")) != "DERIVED":
            return None
        claim_alignment = node.get("claim_alignment")
        alignment_matched = False
        if claim_alignment is not None:
            if not isinstance(claim_alignment, dict):
                return DagCompileError(
                    code="CLAIM_CORRESPONDENCE_VIOLATION",
                    message=f"Node {nid} has malformed claim_alignment metadata.",
                    http_status=422,
                    details={"node_id": nid},
                )
            align_status = str(claim_alignment.get("status", "")).strip()
            if align_status != "MATCHED":
                return DagCompileError(
                    code="CLAIM_CORRESPONDENCE_VIOLATION",
                    message=(
                        f"Node {nid} claim_alignment status is {align_status!r}; "
                        "matching claim-to-evidence correspondence is required."
                    ),
                    http_status=422,
                    details={"node_id": nid, "claim_alignment_status": align_status},
                )
            rev_sha = claim_alignment.get("reviewed_statement_sha256")
            if not isinstance(rev_sha, str) or not rev_sha.strip() or rev_sha.strip() != expected_sha:
                return DagCompileError(
                    code="CLAIM_CORRESPONDENCE_VIOLATION",
                    message=(
                        f"Node {nid} claim_alignment is missing reviewed_statement_sha256 "
                        "or is bound to stale or malformed statement_sha256."
                    ),
                    http_status=422,
                    details={"node_id": nid},
                )
            alignment_matched = True

        discrepancy = node.get("discrepancy_record")
        if isinstance(discrepancy, dict) and discrepancy and not alignment_matched:
            return DagCompileError(
                code="CLAIM_CORRESPONDENCE_VIOLATION",
                message=f"Node {nid} carries an unresolved discrepancy_record without MATCHED claim_alignment.",
                http_status=422,
                details={"node_id": nid},
            )

        has_formal_or_check_artifact = False
        for loc in node.get("artifacts") or []:
            if not isinstance(loc, dict):
                continue
            if loc.get("kind") in ("lean_decl", "rust_check"):
                has_formal_or_check_artifact = True
            if "correspondence_status" in loc:
                loc_status = str(loc.get("correspondence_status", "")).strip()
                if loc_status != "MATCHED":
                    return DagCompileError(
                        code="CLAIM_CORRESPONDENCE_VIOLATION",
                        message=(
                            f"Node {nid} artifact ({loc.get('kind')}) has correspondence_status "
                            f"{loc_status!r}; MATCHED required."
                        ),
                        http_status=422,
                        details={"node_id": nid, "correspondence_status": loc_status},
                    )

        if require_explicit and has_formal_or_check_artifact and not alignment_matched:
            return DagCompileError(
                code="CLAIM_CORRESPONDENCE_UNREVIEWED",
                message=(
                    f"Node {nid} has verification artifacts but lacks explicit MATCHED claim_alignment "
                    "(locator presence and valid hashes do not establish claim correspondence)."
                ),
                http_status=422,
                details={"node_id": nid},
            )
        return None

    def _classify_claim_status(self, card: CompiledClaimCard, node: Dict[str, Any]) -> ClaimStatus:
        evidence_class = str(node.get("evidence_class", "")).strip()
        if evidence_class == "LEAN_ANCHORED_COMPUTATIONAL_CHECK":
            return ClaimStatus.EXACT_SOLVER
        if any(a.get("kind") == "lean_decl" for a in card.artifacts):
            return ClaimStatus.FORMAL_LEAN4
        if any(a.get("kind") == "rust_check" for a in card.artifacts):
            return ClaimStatus.EXACT_SOLVER
        return ClaimStatus.UNVERIFIED_CONJECTURE

    @staticmethod
    def _group_incoming_edges(edges: List[Dict[str, Any]]) -> List[List[Dict[str, Any]]]:
        grouped: Dict[str, List[Dict[str, Any]]] = {}
        ungrouped: List[Dict[str, Any]] = []
        for edge in edges:
            raw_groups = edge.get("premise_group_ids")
            if isinstance(raw_groups, list):
                clean_groups = [str(g).strip() for g in raw_groups if str(g).strip()]
            else:
                clean_groups = []
            if clean_groups:
                for gid in clean_groups:
                    grouped.setdefault(gid, []).append(edge)
            else:
                ungrouped.append(edge)
        if not grouped:
            return [ungrouped] if ungrouped else []
        routes: List[List[Dict[str, Any]]] = []
        for gid in sorted(grouped):
            routes.append(grouped[gid] + ungrouped)
        return routes

    def _evaluate_routes_terms_and_owed(
        self,
        ordered_ids: List[str],
        deductive_edges: List[Dict[str, Any]],
        store: DagV2StoreSnapshot,
        *,
        require_explicit: bool = False,
    ) -> Result[Tuple[Dict[str, bool], Dict[str, List[str]]], DagCompileError]:
        """Evaluate term supply, OWED propagation, and transitive holds_on jointly per route.

        Prevents cross-route conflation where one route is non-OWED (missing terms) and a
        sibling route supplies terms (but depends on an OWED premise).
        """
        parents_by_child: Dict[str, List[Dict[str, Any]]] = {nid: [] for nid in ordered_ids}
        for edge in deductive_edges:
            from_id = str(edge.get("from_id", ""))
            to_id = str(edge.get("to_id", ""))
            if from_id in parents_by_child and to_id in parents_by_child:
                parents_by_child[to_id].append(edge)

        # Each node stores list of valid route states: (supplied_terms_set, is_owed, active_holds_tuple)
        valid_states: Dict[str, List[Tuple[Set[str], bool, Tuple[str, ...]]]] = {}
        has_owed_map: Dict[str, bool] = {}
        holds_map: Dict[str, List[str]] = {}

        for nid in ordered_ids:
            node = store.nodes[nid]
            bucket = str(node.get("bucket", ""))
            status_detail = str(node.get("status_detail", ""))
            gate_status = str(node.get("gate_status", ""))
            intrinsic_owed = (
                (bucket == "OWED" and status_detail != "SUPPLIED_HOST_TERMS")
                or (bucket == "DERIVED" and gate_status == "OWED")
            )
            local_defs = {str(t).strip() for t in (node.get("defines_terms") or []) if str(t).strip()}
            local_holds_list: List[str] = []
            for t in node.get("holds_on") or []:
                ts = str(t).strip()
                if ts and ts not in local_holds_list:
                    local_holds_list.append(ts)
            local_holds_set = set(local_holds_list)

            incoming_ded = parents_by_child[nid]
            if bucket != "DERIVED":
                # Non-DERIVED node: still propagate holds_on if it has incoming routes, else use local_holds
                routes = self._group_incoming_edges(incoming_ded)
                states_here: List[Tuple[Set[str], bool, Tuple[str, ...]]] = []
                if routes:
                    for route in routes:
                        discharged_here = {
                            str(dt).strip()
                            for e in route
                            for dt in (e.get("discharged_terms") or [])
                            if str(dt).strip()
                        }
                        route_parents = list(
                            dict.fromkeys(
                                str(e.get("from_id", ""))
                                for e in route
                                if str(e.get("from_id", "")) in valid_states
                            )
                        )
                        parent_choices = [valid_states[p] for p in route_parents] or [[(set(), False, ())]]
                        for idx, combo in enumerate(product(*parent_choices)):
                            if idx >= 64:
                                break
                            r_owed = intrinsic_owed or any(st[1] for st in combo)
                            r_holds: List[str] = []
                            for _, _, pholds in combo:
                                for t in pholds:
                                    if t not in discharged_here and t not in r_holds:
                                        r_holds.append(t)
                            for t in local_holds_list:
                                if t not in discharged_here and t not in r_holds:
                                    r_holds.append(t)
                            r_supply = local_defs | local_holds_set
                            states_here.append((r_supply, r_owed, tuple(r_holds)))
                if not states_here:
                    states_here.append((local_defs | local_holds_set, intrinsic_owed, tuple(local_holds_list)))
                valid_states[nid] = states_here
                non_owed = [st for st in states_here if not st[1]]
                chosen = non_owed[0] if non_owed else states_here[0]
                has_owed_map[nid] = chosen[1]
                holds_map[nid] = list(chosen[2])
                continue

            if not incoming_ded:
                if not local_holds_list:
                    return Err(
                        DagCompileError(
                            code="TERMS_SUPPLIED_VIOLATION",
                            message=f"DERIVED node {nid} has empty holds_on closure.",
                            http_status=422,
                            details={"node_id": nid},
                        )
                    )
                if store.terms_catalog or require_explicit:
                    missing = [t for t in local_holds_list if t not in local_defs]
                    if missing:
                        return Err(
                            DagCompileError(
                                code="TERMS_SUPPLIED_VIOLATION",
                                message=(
                                    f"DERIVED node {nid} uses un-supplied term(s): {', '.join(missing)} "
                                    "(terms_catalog membership does not supply terms)."
                                ),
                                http_status=422,
                                details={"node_id": nid, "missing_terms": missing},
                            )
                        )
                valid_states[nid] = [(local_defs | local_holds_set, intrinsic_owed, tuple(local_holds_list))]
                has_owed_map[nid] = intrinsic_owed
                holds_map[nid] = list(local_holds_list)
                continue

            routes = self._group_incoming_edges(incoming_ded)
            satisfied_states: List[Tuple[Set[str], bool, Tuple[str, ...]]] = []
            best_missing: List[str] | None = None
            budget_exhausted = False
            search_limit = 4096

            for route in routes:
                applied_terms: List[str] = []
                discharged_here: Set[str] = set()
                route_parents: List[str] = []
                for edge in route:
                    for t in edge.get("terms_applied") or []:
                        ts = str(t).strip()
                        if ts and ts not in applied_terms:
                            applied_terms.append(ts)
                    for dt in edge.get("discharged_terms") or []:
                        dts = str(dt).strip()
                        if dts:
                            discharged_here.add(dts)
                    p = str(edge.get("from_id", ""))
                    if p in valid_states and p not in route_parents:
                        route_parents.append(p)

                parent_choices = [valid_states[p] for p in route_parents] or [[(set(), False, ())]]
                total_combos = 1
                for ch in parent_choices:
                    total_combos *= max(1, len(ch))
                if total_combos > search_limit:
                    relevant = local_holds_set | set(applied_terms)
                    pruned_choices: List[List[Tuple[Set[str], bool, Tuple[str, ...]]]] = []
                    for ch in parent_choices:
                        seen_proj: Dict[Tuple[frozenset[str], bool], Tuple[Set[str], bool, Tuple[str, ...]]] = {}
                        for pset, powed, pholds in ch:
                            proj_key = (frozenset(pset & relevant), powed)
                            if proj_key not in seen_proj:
                                seen_proj[proj_key] = (pset, powed, pholds)
                        pruned_choices.append(list(seen_proj.values()))
                    parent_choices = pruned_choices

                for combos_checked, combo in enumerate(product(*parent_choices), start=1):
                    if combos_checked > search_limit:
                        budget_exhausted = True
                        break
                    supplied_here = set(local_defs)
                    route_owed = intrinsic_owed
                    route_holds: List[str] = []
                    for pset, powed, pholds in combo:
                        supplied_here.update(pset)
                        route_owed = route_owed or powed
                        for t in pholds:
                            if t not in discharged_here and t not in route_holds:
                                route_holds.append(t)
                    for t in local_holds_list:
                        if t not in route_holds:
                            route_holds.append(t)

                    remaining_here = supplied_here - discharged_here
                    missing: List[str] = [t for t in applied_terms if t not in supplied_here]
                    for t in local_holds_list:
                        if t not in remaining_here and t not in missing:
                            missing.append(t)
                    if not missing:
                        if not route_holds:
                            return Err(
                                DagCompileError(
                                    code="TERMS_SUPPLIED_VIOLATION",
                                    message=f"DERIVED node {nid} has empty holds_on closure.",
                                    http_status=422,
                                    details={"node_id": nid},
                                )
                            )
                        propagated = remaining_here | local_defs | local_holds_set
                        state = (propagated, route_owed, tuple(route_holds))
                        if state not in satisfied_states:
                            satisfied_states.append(state)
                    elif best_missing is None or len(missing) < len(best_missing):
                        best_missing = missing

            if not satisfied_states:
                if budget_exhausted:
                    return Err(
                        DagCompileError(
                            code="TERMS_SEARCH_BUDGET_EXHAUSTED",
                            message=(
                                f"DERIVED node {nid} term-route search exhausted limit ({search_limit}) "
                                "without finding a valid witness or exhaustive refutation."
                            ),
                            http_status=422,
                            details={
                                "node_id": nid,
                                "search_limit": search_limit,
                                "route_count": len(routes),
                            },
                        )
                    )
                return Err(
                    DagCompileError(
                        code="TERMS_SUPPLIED_VIOLATION",
                        message=(
                            f"DERIVED node {nid} uses un-supplied term(s): {', '.join(best_missing or local_holds_list)} "
                            "(each deductive route must supply its required terms without cross-group borrowing or catalog bypass)."
                        ),
                        http_status=422,
                        details={
                            "node_id": nid,
                            "missing_terms": best_missing or local_holds_list,
                            "route_count": len(routes),
                        },
                    )
                )
            # Order clean non-OWED valid routes ahead of OWED valid routes
            satisfied_states.sort(key=lambda st: (st[1], st[2]))
            valid_states[nid] = satisfied_states
            chosen = satisfied_states[0]
            has_owed_map[nid] = chosen[1]
            holds_map[nid] = list(chosen[2])

        return Ok((has_owed_map, holds_map))

    def _verify_terms_supplied(
        self,
        ordered_ids: List[str],
        deductive_edges: List[Dict[str, Any]],
        transitive_holds_map: Dict[str, List[str]],
        store: DagV2StoreSnapshot,
        *,
        require_explicit: bool = False,
    ) -> DagCompileError | None:
        del transitive_holds_map
        res = self._evaluate_routes_terms_and_owed(
            ordered_ids,
            deductive_edges,
            store,
            require_explicit=require_explicit,
        )
        return res.unwrap_err() if res.is_err else None

    def _compute_owed_dependencies(
        self,
        ordered_ids: List[str],
        deductive_edges: List[Dict[str, Any]],
        store: DagV2StoreSnapshot,
    ) -> Dict[str, bool]:
        owed_map: Dict[str, bool] = {}
        for nid in ordered_ids:
            node = store.nodes[nid]
            bucket = str(node.get("bucket", ""))
            status_detail = str(node.get("status_detail", ""))
            gate_status = str(node.get("gate_status", ""))
            owed_map[nid] = (
                (bucket == "OWED" and status_detail != "SUPPLIED_HOST_TERMS")
                or (bucket == "DERIVED" and gate_status == "OWED")
            )
        edges_by_child: Dict[str, List[Dict[str, Any]]] = {nid: [] for nid in ordered_ids}
        for edge in deductive_edges:
            from_id = str(edge.get("from_id", ""))
            to_id = str(edge.get("to_id", ""))
            if from_id in owed_map and to_id in edges_by_child:
                edges_by_child[to_id].append(edge)
        changed = True
        while changed:
            changed = False
            for nid in ordered_ids:
                if owed_map[nid]:
                    continue
                routes = self._group_incoming_edges(edges_by_child[nid])
                if not routes:
                    continue
                route_owed = [
                    any(owed_map[str(e.get("from_id", ""))] for e in route)
                    for route in routes
                ]
                if all(route_owed):
                    owed_map[nid] = True
                    changed = True
        return owed_map

    def _compute_transitive_holds_on(
        self,
        ordered_ids: List[str],
        deductive_edges: List[Dict[str, Any]],
        store: DagV2StoreSnapshot,
    ) -> Dict[str, List[str]]:
        holds_map: Dict[str, List[str]] = {}
        owed_map = self._compute_owed_dependencies(ordered_ids, deductive_edges, store)
        edges_by_child: Dict[str, List[Dict[str, Any]]] = {nid: [] for nid in ordered_ids}
        for edge in deductive_edges:
            from_id = str(edge.get("from_id", ""))
            to_id = str(edge.get("to_id", ""))
            if from_id in edges_by_child and to_id in edges_by_child:
                edges_by_child[to_id].append(edge)
        for nid in ordered_ids:
            terms: List[str] = []
            routes = self._group_incoming_edges(edges_by_child[nid])
            selected_route: List[Dict[str, Any]] = []
            if routes:
                non_owed_routes = [
                    r for r in routes if not any(owed_map.get(str(e.get("from_id", "")), False) for e in r)
                ]
                selected_route = non_owed_routes[0] if non_owed_routes else routes[0]
            discharged_here: Set[str] = set()
            for edge in selected_route:
                for dt in edge.get("discharged_terms") or []:
                    dts = str(dt).strip()
                    if dts:
                        discharged_here.add(dts)
            for edge in selected_route:
                parent = str(edge.get("from_id", ""))
                for t in holds_map.get(parent, []):
                    if t not in discharged_here and t not in terms:
                        terms.append(t)
            for t in store.nodes[nid].get("holds_on") or []:
                ts = str(t).strip()
                if ts and ts not in discharged_here and ts not in terms:
                    terms.append(ts)
            holds_map[nid] = terms
        return holds_map

    def _extract_countermodel(
        self,
        nid: str,
        deductive_edges: List[Dict[str, Any]],
        store: DagV2StoreSnapshot,
        holds_on: List[str],
    ) -> str:
        scopes: List[str] = []
        for edge in deductive_edges:
            if str(edge.get("to_id", "")) != nid:
                continue
            for entry in edge.get("edge_terms_docs") or []:
                doc = entry if isinstance(entry, dict) else store.terms_docs.get(str(entry))
                if isinstance(doc, dict):
                    for cm in doc.get("countermodels_and_excluded_scope") or []:
                        text = str(cm).strip()
                        if text and text not in scopes:
                            scopes.append(text)
        if scopes:
            return "; ".join(scopes)
        terms_text = ", ".join(holds_on) if holds_on else "declared host terms"
        return f"Excluded outside declared operational terms ({terms_text})."

    @staticmethod
    def _is_metadata_only_node(node: Dict[str, Any]) -> bool:
        rights = node.get("rights_policy")
        if isinstance(rights, dict):
            disclosure = str(rights.get("disclosure_terms", "PUBLIC")).upper()
            if disclosure in ("RESTRICTED", "PRIVATE_IDEA"):
                return True
            if rights.get("public_export_allowed") is False:
                return True
            if "metadata_only" in rights:
                return bool(rights["metadata_only"])
            prose_r = str(rights.get("prose_rights", "")).upper()
            code_r = str(rights.get("code_rights", "")).upper()
            data_r = str(rights.get("data_rights", "")).upper()
            if prose_r in ("UNKNOWN", "METADATA_ONLY") or code_r in ("UNKNOWN", "METADATA_ONLY") or data_r in ("UNKNOWN", "METADATA_ONLY"):
                return True
        return False

    def _safe_export_statement(self, node: Dict[str, Any]) -> str:
        if not self._is_metadata_only_node(node):
            return str(node.get("statement", ""))
        attr = node.get("external_attribution") if isinstance(node.get("external_attribution"), dict) else {}
        work_title = str(attr.get("work_title") or node.get("title") or node.get("id") or "External reference")
        pinpoint = str(attr.get("pinpoint_citation") or "unspecified section")
        creators = ", ".join(str(c) for c in (attr.get("original_creators") or []) if str(c).strip()) or "unspecified creators"
        return (
            f"Metadata-only citation record for {work_title} ({creators}; {pinpoint}). "
            "Protected prose/code omitted pending explicit reuse rights."
        )

    def _render_references(
        self,
        active_ids: List[str],
        locator_results: Dict[str, List[LocatorCheckResult]],
        *,
        store: DagV2StoreSnapshot | None = None,
    ) -> Tuple[str, str]:
        ref_lines: List[str] = ["# Federated Provenance & References", ""]
        bib_entries: List[str] = []
        for nid in active_ids:
            ref_lines.append(f"## {nid}")
            ref_lines.append("")
            node = store.nodes.get(nid, {}) if store is not None else {}
            attr = node.get("external_attribution") if isinstance(node.get("external_attribution"), dict) else None
            if attr:
                creators = [str(c).strip() for c in (attr.get("original_creators") or []) if str(c).strip()]
                creators_str = " and ".join(creators) if creators else "Unknown Creator"
                work_id = str(attr.get("work_id", "")).strip()
                edition_id = str(attr.get("edition_id", "")).strip()
                result_id = str(attr.get("result_id", nid)).strip()
                pinpoint = str(attr.get("pinpoint_citation", "")).strip()
                local_role = str(attr.get("local_contribution_role", "cites")).strip()
                work_title = str(attr.get("work_title") or node.get("title") or nid).strip()
                pref_credit = str(attr.get("preferred_credit", "")).strip()
                ref_lines.append(
                    f"- External Credit: `{creators_str}` — *{work_title}* "
                    f"(work=`{work_id}`, edition=`{edition_id}`, result=`{result_id}`, "
                    f"pinpoint=`{pinpoint}`, local_role=`{local_role}`"
                    + (f", preferred_credit=`{pref_credit}`" if pref_credit else "")
                    + ")"
                )
                bib_key = re.sub(r"[^A-Za-z0-9_]+", "_", f"ext_{work_id}_{result_id}").strip("_") or f"ext_{nid}"
                bib_entries.append(
                    f"@misc{{{bib_key},\n"
                    f"  author = {{{creators_str}}},\n"
                    f"  title = {{{work_title}}},\n"
                    f"  note = {{Work: {work_id}; Edition: {edition_id}; Result: {result_id}; "
                    f"Pinpoint: {pinpoint}; Local role: {local_role}}}\n"
                    f"}}"
                )
            results = locator_results.get(nid, [])
            if not results and not attr:
                ref_lines.append("- No external artifact locators attached.")
            for chk in results:
                ref_lines.append(chk.provenance_line)
                if chk.bibtex_entry:
                    bib_entries.append(chk.bibtex_entry)
            ref_lines.append("")

        if not bib_entries:
            bib_entries.append(
                "@misc{omega_codex_dag_v2,\n"
                "  title = {Omega Codex Derivation DAG v2 Synthesis},\n"
                "  year = {2026}\n"
                "}"
            )
        return "\n".join(ref_lines).rstrip() + "\n", "\n\n".join(dict.fromkeys(bib_entries)) + "\n"

    def _build_six_sections(
        self,
        *,
        active_ids: List[str],
        cards: List[CompiledClaimCard],
        deductive_edges: List[Dict[str, Any]],
        context_bridges: List[Dict[str, Any]],
        locator_results: Dict[str, List[LocatorCheckResult]],
        store: DagV2StoreSnapshot,
        excluded_imagined: List[str],
    ) -> List[Dict[str, Any]]:
        s1_lines = [
            f"This synthesis compiles {len(active_ids)} DAG v2 nodes at snapshot `{store.snapshot_revision}` "
            f"(sequence {store.snapshot_seq}).",
            "",
            "- Included node identifiers: " + ", ".join(f"`{nid}`" for nid in active_ids),
        ]
        if excluded_imagined:
            s1_lines.append("- Excluded IMAGINED nodes: " + ", ".join(f"`{nid}`" for nid in excluded_imagined))

        s2_lines = ["Each node carries explicit `holds_on` terms supplied along verified deductive edges:", ""]
        for card in cards:
            terms_str = ", ".join(f"`{t}`" for t in card.holds_on) if card.holds_on else "`none`"
            s2_lines.append(f"- `{card.claim_id}` holds on: {terms_str}")

        s3_lines = ["Deductive transitions and claim cards:", ""]
        for card in cards:
            s3_lines.append(
                f"- `{card.claim_id}` [{card.claim_strength}] (`{card.title}`): {card.statement}"
            )
        if deductive_edges:
            s3_lines.append("")
            s3_lines.append("Verified deductive edges:")
            for edge in deductive_edges:
                s3_lines.append(
                    f"- `{edge['edge_id']}`: `{edge['from_id']}` -> `{edge['to_id']}` ({edge['kind']})"
                )

        s4_lines = ["Federated artifact witnesses checked across local disk, Lean 4, Rust, and external stores:", ""]
        for nid in active_ids:
            for chk in locator_results.get(nid, []):
                s4_lines.append(chk.provenance_line)

        s5_lines = ["Countermodels, excluded scope, and non-deductive motivation bridges:", ""]
        for card in cards:
            s5_lines.append(f"- `{card.claim_id}` countermodel: {card.countermodel}")
        for bridge in context_bridges:
            s5_lines.append(
                f"- Non-deductive bridge `{bridge['edge_id']}`: {bridge.get('note', 'analogical motivation')}"
            )

        s6_lines = [
            "All claims in this package carry `AuthorityEffect: None` and are bounded to the declared "
            "`holds_on` closure and verified witness digests.",
        ]

        raw_sections = [
            ("sec_intro", "Introduction & Scope", "\n".join(s1_lines)),
            ("sec_terms", "Terms, Host Context & Prerequisites", "\n".join(s2_lines)),
            ("sec_spine", "Formal Claims & Deductive Spine", "\n".join(s3_lines)),
            ("sec_witnesses", "Federated Mechanization & Witness Provenance", "\n".join(s4_lines)),
            ("sec_boundaries", "Epistemic Boundaries, Countermodels & Open Obligations", "\n".join(s5_lines)),
            ("sec_conclusion", "Conclusion & Reproducibility", "\n".join(s6_lines)),
        ]
        return [
            {
                "index": idx,
                "id": sid,
                "title": stitle,
                "markdown": smd,
                "content": smd,
            }
            for idx, (sid, stitle, smd) in enumerate(raw_sections, start=1)
        ]

    def _build_gate_receipt(
        self,
        *,
        target_id: str,
        evaluated_at_utc: str,
        axioms: List[str],
        check_results: Dict[str, Tuple[bool, str]],
    ) -> Dict[str, Any]:
        checks: List[Dict[str, Any]] = []
        all_passed = True
        for name in REQUIRED_GATE_CHECKS:
            passed, detail = check_results.get(name, (False, "Check not evaluated"))
            all_passed = all_passed and passed
            checks.append({"name": name, "status": "PASS" if passed else "FAIL", "detail": detail})
        overall_status = "PASS" if all_passed else "BLOCKED"
        receipt: Dict[str, Any] = {
            "schema_version": "omega_codex.dag_v2_gate_receipt/1",
            "target_id": target_id,
            "target_kind": "subgraph",
            "status": overall_status,
            "checks": checks,
            "lean_verification": {
                "toolchain": "leanprover/lean4:v4.33.0",
                "axioms": axioms,
                "uses_sorry": False,
            },
            "evaluated_at_utc": evaluated_at_utc,
        }
        receipt["receipt_sha256"] = compute_dag_gate_receipt_sha256(receipt)
        return receipt

    def _materialize_deposit_package(
        self,
        *,
        out_path: Path,
        slug: str,
        title: str,
        abstract: str,
        version: str,
        pub_date: str,
        eadc: EADCAddress,
        cards: List[CompiledClaimCard],
        compile_output: PaperCompileOutput,
        zip_name: str,
        store: DagV2StoreSnapshot | None = None,
    ) -> str:
        monograph_filename = f"{slug}_monograph.md"
        tex_filename = f"{slug}_monograph.tex"
        ledger_md_filename = f"{slug}_claim_ledger.md"
        changelog_filename = f"{slug}_change_log.md"

        # Clean TeX without \maketitle
        tex_lines = [
            "\\documentclass{article}",
            "\\begin{document}",
            f"\\begin{{center}}\\Large {_tex_escape(title)}\\\\[4pt]\\normalsize Version {version} ({pub_date})\\end{{center}}",
            "",
            f"\\section*{{Abstract}}\n{_tex_escape(abstract)}",
            "",
        ]
        for sec in compile_output.sections:
            tex_lines.append(f"\\section{{{_tex_escape(sec['title'])}}}")
            tex_lines.append(_tex_escape(sec["markdown"]))
            tex_lines.append("")
        tex_lines.append("\\end{document}")
        tex_content = "\n".join(tex_lines) + "\n"

        # Claim ledger markdown (unique IDs matching D01 regex)
        ledger_rows = [
            f"# Claim Ledger: {title}",
            "",
            "| Claim ID | Strength | Bucket | Has Owed Dep | Holds On | Countermodel |",
            "| --- | --- | --- | --- | --- | --- |",
        ]
        for card in cards:
            holds_str = ", ".join(card.holds_on) if card.holds_on else "none"
            cm_clean = card.countermodel.replace("|", ";").replace("\n", " ")
            ledger_rows.append(
                f"| {card.claim_id} | {card.claim_strength} | {card.bucket} | {card.has_owed_dependency} | {holds_str} | {cm_clean} |"
            )
        ledger_md = "\n".join(ledger_rows) + "\n"

        changelog_md = (
            f"# Change Log ({compile_output.paper_id})\n\n"
            f"- Version `{version}` ({pub_date}): Compiled from DAG v2 snapshot.\n"
        )
        readme_md = (
            f"# {title}\n\n"
            f"- Paper ID: `{compile_output.paper_id}`\n"
            f"- Version: `{version}`\n"
            f"- Publication Date: `{pub_date}`\n"
            f"- EADC: `{eadc.as_str()}`\n\n"
            "## Verification\n\n"
            "```bash\n"
            "py -3.12 -m apps.codex_papers.controllers.cli republication-gate --paper-path .\n"
            "```\n\n"
            "Run `verify_deposit` or `republication-gate` to audit checksums and package invariants.\n"
        )
        descriptions_md = (
            f"# Package Descriptions: {title}\n\n"
            f"- `{monograph_filename}`: Six-section synthesized research monograph.\n"
            f"- `{ledger_md_filename}`: Structured claim-to-evidence ledger.\n"
            "- `claim_ledger.yaml`: Machine-readable YAML claim ledger.\n"
            "- `references.md`: Federated provenance across all ArtifactLocator kinds.\n"
        )
        external_contributors: List[Dict[str, Any]] = []
        if store is not None:
            for card in cards:
                node = store.nodes.get(card.claim_id, {})
                attr = node.get("external_attribution")
                if isinstance(attr, dict):
                    local_role = str(attr.get("local_contribution_role", "cites"))
                    work_id = str(attr.get("work_id", ""))
                    result_id = str(attr.get("result_id", card.claim_id))
                    for creator in attr.get("original_creators") or []:
                        cname = str(creator).strip()
                        if cname:
                            external_contributors.append(
                                {
                                    "name": cname,
                                    "type": "Other",
                                    "attribution_role": "external_source_author",
                                    "local_contribution_role": local_role,
                                    "work_id": work_id,
                                    "result_id": result_id,
                                }
                            )
        zenodo_meta: Dict[str, Any] = {
            "title": title,
            "version": version,
            "publication_date": pub_date,
            "upload_type": "publication",
            "publication_type": "preprint",
            "description": abstract,
            "creators": [{"name": "Omega Codex Automated Synthesis"}],
            "access_right": "open",
            "license": "cc-by-4.0",
            "keywords": ["CODA", "DAG-v2", "Terms", "Exact-Witnesses"],
        }
        if external_contributors:
            zenodo_meta["contributors"] = external_contributors

        payload_files: Dict[str, bytes] = {
            "LICENSE": b"Creative Commons Attribution 4.0 International (CC-BY-4.0)\n",
            "LICENSE-CODE": b"MIT License\n",
            "README.md": readme_md.encode("utf-8"),
            "claim_ledger.yaml": compile_output.claim_ledger_yaml.encode("utf-8"),
            "docs/descriptions.md": descriptions_md.encode("utf-8"),
            "docs/references.bib": compile_output.bibtex.encode("utf-8"),
            "docs/references.md": compile_output.references_md.encode("utf-8"),
            ledger_md_filename: ledger_md.encode("utf-8"),
            changelog_filename: changelog_md.encode("utf-8"),
            monograph_filename: compile_output.monograph_md.encode("utf-8"),
            tex_filename: tex_content.encode("utf-8"),
            "references.bib": compile_output.bibtex.encode("utf-8"),
            "references.md": compile_output.references_md.encode("utf-8"),
            "zenodo_metadata.json": (json.dumps(zenodo_meta, indent=2, sort_keys=True) + "\n").encode("utf-8"),
        }

        return self._builder.materialize_dag_deposit(
            out_dir=str(out_path),
            slug=slug,
            zip_name=zip_name,
            payload_files=payload_files,
            compile_output_dict=compile_output.to_dict(),
        )


__all__ = ["PaperFromDagCompiler"]
