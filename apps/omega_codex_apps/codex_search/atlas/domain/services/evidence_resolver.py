"""Pure domain services for evidence-state resolution, claim contracts, and result cards."""

from __future__ import annotations

import csv
import hashlib
import io
import json
import re
from typing import Any, Callable

from ..models import (
    ArtifactLocator,
    BlobTruncationMeta,
    BlobTruncationPolicy,
    ClaimContract,
    EvidenceState,
    ExternalUriLocator,
    GitBlobLocator,
    GraphDbLocator,
    HumanReviewRecord,
    LeanDeclLocator,
    LocalDiskLocator,
    LocatorHealthStatus,
    ObjectStorageLocator,
    PostgresPgvectorLocator,
    ResultCard,
    RustCheckLocator,
    SubjectClassification,
    SubjectEntry,
    VectorStoreLocator,
    compute_blob_truncation,
    parse_artifact_locator,
)

WITNESS_LINE_RE = re.compile(r"^(countermodel|obstructs):\s+(.+)$", re.IGNORECASE)


def parse_subject_taxonomy(
    dag_subjects_tsv: str,
    vocabulary_raw: list[dict[str, Any]],
    extensions_raw_list: list[list[dict[str, Any]]] | None = None,
) -> dict[str, SubjectClassification]:
    """Parse `dag/taxonomy/dag_subjects.tsv`, `vocabulary.json`, and extension registries into domain classifications."""
    vocab_by_key: dict[str, tuple[str, str, str]] = {}
    all_entries: list[dict[str, Any]] = list(vocabulary_raw)
    if extensions_raw_list:
        for ext_entries in extensions_raw_list:
            if isinstance(ext_entries, list):
                all_entries.extend(ext_entries)
    for entry in all_entries:
        if isinstance(entry, dict) and entry.get("key"):
            key = str(entry["key"]).strip()
            vocab_by_key[key] = (
                str(entry.get("system", "")).strip(),
                str(entry.get("code", "")).strip(),
                str(entry.get("label", "")).strip(),
            )

    def make_entry(key: str, role: str) -> SubjectEntry:
        system, code, label = vocab_by_key.get(key, ("LOCAL", key, key))
        return SubjectEntry(key=key, system=system, code=code, label=label, role=role)

    out: dict[str, SubjectClassification] = {}
    reader = csv.DictReader(io.StringIO(dag_subjects_tsv), delimiter="\t")
    for row in reader:
        dag_id = (row.get("dag_id") or "").strip()
        if not dag_id:
            continue
        prim_key = (row.get("primary") or "").strip()
        primary = make_entry(prim_key, "primary") if prim_key else None
        sec_keys = [k.strip() for k in (row.get("secondary") or "").split(",") if k.strip()]
        secondaries = tuple(make_entry(k, "secondary") for k in sec_keys)
        out[dag_id] = SubjectClassification(
            topic_review=(row.get("topic_review") or "").strip(),
            claim_role=(row.get("claim_role") or "").strip(),
            role_basis=(row.get("role_basis") or "").strip(),
            descriptive_slug=(row.get("descriptive_slug") or "").strip(),
            primary_subject=primary,
            secondary_subjects=secondaries,
            source_stage_context=(row.get("source_stage_context") or "").strip(),
            matching_subject_source=(row.get("matching_subject_source") or "").strip(),
            reviewed_against=(row.get("reviewed_against") or "").strip(),
            review_comparison=(row.get("review_comparison") or "").strip(),
            rationale=(row.get("rationale") or "").strip(),
        )
    return out


GIT_BLOB_OID_RE = re.compile(r"^[0-9a-f]{40}$")


def parse_atlas_relocations_tsv(
    relocations_tsv: str,
    tracked_set: set[str],
    git_blob_oid_hex: Callable[[str], str],
) -> dict[str, str]:
    """Parse `dag/taxonomy/atlas_relocations.tsv` into verified `registered_path -> current_path` mappings.

    Fail-closed: requires an `identical_git_blob` column with a well-formed 40-hex Git blob SHA-1 on every
    accepted row, `registered_path` absent from `tracked_set`, `current_path` present in `tracked_set`,
    and `git_blob_oid_hex(current_path)` equal to `identical_git_blob`.
    """
    relocs: dict[str, str] = {}
    reader = csv.DictReader(io.StringIO(relocations_tsv), delimiter="\t")
    if not reader.fieldnames or "identical_git_blob" not in reader.fieldnames:
        return relocs
    for row in reader:
        reg = (row.get("registered_path") or "").strip()
        cur = (row.get("current_path") or "").strip()
        expected_blob = (row.get("identical_git_blob") or "").strip().lower()
        if not reg or not cur:
            continue
        if not GIT_BLOB_OID_RE.fullmatch(expected_blob):
            continue
        if reg in tracked_set or cur not in tracked_set:
            continue
        if git_blob_oid_hex(cur).strip().lower() != expected_blob:
            continue
        relocs[reg] = cur
    return relocs


def resolve_discharging_nodes(nid: str, nodes_by_id: dict[str, Any], in_edges: dict[str, list[dict[str, Any]]]) -> list[str]:
    """Identify DER-* nodes that discharge a DISCHARGED_PROOF_OBLIGATION node."""
    n = nodes_by_id.get(nid, {})
    if n.get("status_detail") != "DISCHARGED_PROOF_OBLIGATION":
        return []
    stmt = n.get("statement", "")
    inc_ext = [
        e["from"]
        for e in in_edges.get(nid, [])
        if e.get("kind") in {"extends_to", "discharges", "derives"}
        and nodes_by_id.get(e["from"], {}).get("bucket") == "DERIVED"
    ]
    cited: list[str] = []
    for m in re.finditer(
        r"(?:Discharged[^.\n]*by|Reconstruction:\s*|discharging[^.\n]*)\s*(DER-[0-9]+)",
        stmt,
        re.IGNORECASE,
    ):
        if m.group(1) in nodes_by_id:
            cited.append(m.group(1))
    if not cited and not inc_ext:
        for d in re.findall(r"\b(DER-[0-9]+)\b", stmt):
            if d in nodes_by_id:
                cited.append(d)
    ordered: list[str] = []
    seen: set[str] = set()
    for d in cited + inc_ext:
        if d not in seen:
            seen.add(d)
            ordered.append(d)
    return ordered


def resolve_evidence_state(
    nid: str,
    nodes_by_id: dict[str, Any],
    audit_by_id: dict[str, Any],
    in_edges: dict[str, list[dict[str, Any]]],
    tracked_set: set[str],
    reloc_map: dict[str, str],
    git_json_loader: Callable[[str], dict[str, Any] | None],
    source_digest: Callable[[str], str],
) -> EvidenceState:
    """Single source of truth for evidence state and permitted verification labels."""
    del in_edges
    n = nodes_by_id.get(nid, {})
    an = audit_by_id.get(nid, {})
    arts = n.get("artifacts", {})
    af = an.get("facets", {})
    lean_af = af.get("lean_4", {})

    resolved_doc_refs: list[str] = []
    for d in arts.get("doc_refs", []):
        actual_d = reloc_map.get(d, d)
        if actual_d in tracked_set and actual_d not in resolved_doc_refs:
            resolved_doc_refs.append(actual_d)
    doc_refs = tuple(resolved_doc_refs)
    prose_referenced = len(doc_refs) > 0

    lean_file = arts.get("lean_file")
    lean_source_present = bool(lean_file and lean_file in tracked_set)

    raw_rec = arts.get("receipt_json")
    actual_rec = reloc_map.get(raw_rec, raw_rec) if raw_rec else None
    lean_receipt_present = bool(actual_rec and actual_rec in tracked_set)

    def matches(path: str, expected: Any) -> bool:
        resolved = reloc_map.get(path, path)
        return isinstance(expected, str) and resolved in tracked_set and source_digest(resolved) == expected

    lean_receipt_verified = False
    if lean_source_present and lean_receipt_present and actual_rec is not None:
        record = git_json_loader(actual_rec) or {}
        imports = record.get("import_closure", record.get("direct_imports", {}))
        lean_receipt_verified = (
            record.get("verified") is True
            and record.get("source") == lean_file
            and matches(lean_file, record.get("source_sha256"))
            and isinstance(imports, dict)
            and all(matches(path, expected) for path, expected in imports.items())
            and (not lean_af or (lean_af.get("receipt_verified") is True and lean_af.get("zero_sorry") is True))
        )

    registered_rust_paths = tuple(arts.get("rust_checks", []))
    existing_rust_checks = tuple(r for r in registered_rust_paths if r in tracked_set)
    rust_check_registered = len(existing_rust_checks) > 0

    mech_af = af.get("mechanization", {})
    gated_summary = mech_af.get("gated_execution_status") or an.get("gated_execution_summary", "NONE")
    gated_checks = mech_af.get("gated_checks") or an.get("gated_checks", [])
    gated_receipts = tuple(g.get("receipt") for g in gated_checks if g.get("receipt") and g.get("receipt") in tracked_set)

    rust_execution_recorded = bool(gated_receipts)
    rust_current_receipt = False
    rust_independently_replayed = False
    if gated_summary in {"VERIFIED", "INDEPENDENTLY_REPLAYED"} and gated_checks:
        current: list[bool] = []
        replayed: list[bool] = []
        for row in gated_checks:
            path, check = row.get("receipt"), row.get("check")
            record = (git_json_loader(path) or {}) if path in tracked_set else {}
            bindings = record.get("bound_sha256", {})
            recorded_check = record.get("check")
            valid = (
                row.get("status") == "MUTATION_EXECUTION_VERIFIED"
                and row.get("commit_binding") == "MATCH"
                and check in existing_rust_checks
                and isinstance(recorded_check, str)
                and isinstance(bindings, dict)
                and recorded_check in bindings
                and nid in record.get("nodes", [])
                and record.get("schema") == "omega_codex.gated_execution_receipt/2"
                and record.get("result") == "PASS"
                and record.get("exit_code") == 0
                and record.get("tests_run", 0) > 0
                and all(record.get(key) == 0 for key in ("errors", "failures", "skipped"))
                and all(matches(check if p == recorded_check else p, h) for p, h in bindings.items())
            )
            current.append(valid)
            replayed.append(
                valid
                and row.get("attestation") == "INDEPENDENTLY_REPLAYED"
                and row.get("independent_replay", {}).get("agrees") is True
            )
        rust_current_receipt = all(current)
        rust_independently_replayed = all(replayed)
        gated_summary = (
            "INDEPENDENTLY_REPLAYED"
            if rust_independently_replayed
            else ("VERIFIED" if rust_current_receipt else "UNVERIFIED")
        )

    hr_record = HumanReviewRecord.from_raw(n.get("human_review_record"))
    human_reviewed = hr_record is not None

    ver_types: list[str] = []
    if prose_referenced:
        ver_types.append("reported_by_source")
    if lean_receipt_verified:
        ver_types.append("formally_checked")
    if rust_check_registered:
        ver_types.append("rust_check_registered")
    if rust_execution_recorded:
        ver_types.append("execution_recorded")
    if rust_current_receipt:
        ver_types.append("numerically_tested")
    if rust_independently_replayed:
        ver_types.append("independently_replayed")
    if human_reviewed:
        ver_types.append("human_reviewed")

    receipt_scope = (
        "TOP_LEVEL_TEST_AND_LEAN_INPUTS_ONLY"
        if gated_receipts
        else ("CHECK_REGISTERED_NO_EXECUTION_RECEIPT" if rust_check_registered else "LEAN_OR_PROSE_ONLY")
    )

    return EvidenceState(
        prose_referenced=prose_referenced,
        existing_doc_refs=doc_refs,
        lean_source_present=lean_source_present,
        lean_file=lean_file if lean_source_present else None,
        lean_receipt_present=lean_receipt_present,
        lean_receipt=actual_rec if lean_receipt_present else None,
        lean_receipt_verified=lean_receipt_verified,
        registered_rust_paths=registered_rust_paths,
        existing_rust_checks=existing_rust_checks,
        missing_registered_rust_paths=tuple(r for r in registered_rust_paths if r not in tracked_set),
        rust_check_registered=rust_check_registered,
        gated_receipts=gated_receipts,
        gated_execution_summary=str(gated_summary),
        rust_execution_recorded=rust_execution_recorded,
        rust_current_receipt=rust_current_receipt,
        rust_independently_replayed=rust_independently_replayed,
        automated_tripartite_classification=str(an.get("classification", "UNCLASSIFIED")),
        human_reviewed=human_reviewed,
        human_review_record=hr_record,
        verification_types=tuple(ver_types),
        receipt_binding_scope=receipt_scope,
    )


def build_claim_contract(
    cid: str,
    nodes_by_id: dict[str, Any],
    audit_by_id: dict[str, Any],
    in_edges: dict[str, list[dict[str, Any]]],
    evidence_state_by_id: dict[str, dict[str, Any]] | None = None,
) -> ClaimContract:
    """Build a ClaimContract value object for a registered or external claim ID."""
    n = nodes_by_id.get(cid)
    if not n:
        return ClaimContract(
            id=cid,
            bucket="TFQM_STAGE_RECORD" if cid.startswith("TFQ-") else "EXTERNAL_REF",
            status_detail="TFQM_STAGE_RECORD" if cid.startswith("TFQ-") else "UNREGISTERED",
            effective_status="HISTORICAL_STAGE_RECORD" if cid.startswith("TFQ-") else "UNREGISTERED",
            holds_on=(),
            defines_terms=(),
            discharged_by=(),
            evidence_refs=(),
            evidence_state={},
            verification_types=(),
            receipt_binding_scope="NONE",
        )
    an = audit_by_id.get(cid, {})
    sd = n.get("status_detail", "")
    b = n.get("bucket", "")
    dischargers = tuple(resolve_discharging_nodes(cid, nodes_by_id, in_edges))
    if sd == "DISCHARGED_PROOF_OBLIGATION":
        eff = "DISCHARGED"
    elif sd == "DERIVED_CONDITIONALLY":
        eff = "DERIVED_CONDITIONALLY"
    elif b == "DERIVED":
        eff = "ESTABLISHED"
    elif sd in {"SUPPLIED_HOST_TERMS", "UNFREEZING_CHOICE"}:
        eff = "SUPPLIED_TERMS"
    elif sd == "PRICED_PROOF_OBLIGATION":
        eff = "PRICED_OPEN"
    elif sd in {"ARCHIVED_UNREPLAYED_PAPER", "UNRECONSTRUCTED_EMPIRICAL_WORKFLOW"}:
        eff = "QUARANTINED_UNVERIFIED"
    elif b == "OWED":
        eff = "OPEN"
    else:
        eff = b

    arts = n.get("artifacts", {})
    ev: list[str] = []
    for k in ("lean_file", "receipt_json"):
        if arts.get(k):
            ev.append(arts[k])
    for rc in arts.get("rust_checks", []):
        if rc not in ev:
            ev.append(rc)
    for g in an.get("gated_checks", []):
        if g.get("receipt") and g["receipt"] not in ev:
            ev.append(g["receipt"])

    ev_state = (evidence_state_by_id or {}).get(cid, {})
    return ClaimContract(
        id=cid,
        code=n.get("code", ""),
        title=n.get("title", ""),
        bucket=b,
        status_detail=sd,
        effective_status=eff,
        holds_on=tuple(n.get("holds_on", [])),
        defines_terms=tuple(n.get("defines_terms", [])),
        discharged_by=dischargers,
        evidence_refs=tuple(ev),
        evidence_state=dict(ev_state),
        verification_types=tuple(ev_state.get("verification_types", [])),
        receipt_binding_scope=ev_state.get(
            "receipt_binding_scope",
            "TOP_LEVEL_TEST_AND_LEAN_INPUTS_ONLY"
            if an.get("gated_checks")
            else ("CHECK_REGISTERED_NO_EXECUTION_RECEIPT" if arts.get("rust_checks") else "LEAN_OR_PROSE_ONLY"),
        ),
    )


def build_result_cards(
    dag: dict[str, Any],
    nodes_by_id: dict[str, Any],
    audit_by_id: dict[str, Any],
    in_edges: dict[str, list[dict[str, Any]]],
    out_edges: dict[str, list[dict[str, Any]]],
    term_definitions: dict[str, list[str]],
    evidence_state_by_id: dict[str, dict[str, Any]],
    commit_sha: str,
    source_spans: dict[str, list[tuple[Any, dict[str, Any]]]] | None = None,
    witnesses: dict[str, list[dict[str, Any]]] | None = None,
    taxonomy_by_id: dict[str, SubjectClassification] | None = None,
) -> list[ResultCard]:
    """Build Layer-2 ResultCard aggregates for every DAG node."""
    cards: list[ResultCard] = []
    for n in dag["nodes"]:
        nid = n["id"]
        contract = build_claim_contract(nid, nodes_by_id, audit_by_id, in_edges, evidence_state_by_id).to_dict()
        arts = n.get("artifacts", {})
        ev_state = evidence_state_by_id[nid]

        holds_on_defs: dict[str, list[dict[str, Any]]] = {}
        for t in n.get("holds_on", []):
            sup_entries: list[dict[str, Any]] = []
            for sid in term_definitions.get(t, []):
                sn = nodes_by_id.get(sid, {})
                sup_entries.append(
                    {
                        "supplier_id": sid,
                        "title": sn.get("title", ""),
                        "status_detail": sn.get("status_detail", ""),
                        "statement": sn.get("statement", ""),
                    }
                )
            holds_on_defs[t] = sup_entries

        stmt = n.get("statement", "")
        counterexamples: list[str] = []
        for sent in re.split(r"(?<=[.;])\s+", stmt):
            if any(
                k in sent.lower()
                for k in (
                    "countermodel",
                    "counterexample",
                    "refut",
                    "fails",
                    "cannot",
                    "no ",
                    "obstruct",
                    "near variant",
                    "ablation",
                    "open",
                    "conditional",
                )
            ):
                counterexamples.append(sent.strip())

        recorded_witnesses = (witnesses or {}).get(nid, [])
        explicit = [f"{w['kind']}: {w['text']}" for w in recorded_witnesses]
        statement_witnesses = [sentence for sentence in counterexamples if WITNESS_LINE_RE.match(sentence)]
        excluded_scope = list(dict.fromkeys([*explicit, *statement_witnesses, *counterexamples[:6]]))
        pointers = (source_spans or {}).get(nid, [])

        ver_types = list(ev_state["verification_types"])
        if contract["discharged_by"]:
            if "formally_checked" not in ver_types and any(
                evidence_state_by_id.get(d, {}).get("lean_receipt_verified") for d in contract["discharged_by"]
            ):
                ver_types.append("formally_checked")
            if "numerically_tested" not in ver_types and any(
                evidence_state_by_id.get(d, {}).get("rust_current_receipt") for d in contract["discharged_by"]
            ):
                ver_types.append("numerically_tested")

        inc_list = in_edges.get(nid, [])
        joint_derivation_premises = [
            {
                "premise_id": e["from"],
                "premise_version": commit_sha,
                "edge_kind": e.get("kind"),
                "is_jointly_required": True,
                "note": e.get("reason") or e.get("note") or "",
            }
            for e in inc_list
            if e.get("kind") in {"derives", "supplies_terms"}
        ]
        inference_steps: list[dict[str, Any]] = []
        if joint_derivation_premises or contract["bucket"] == "DERIVED":
            if ev_state["lean_receipt_verified"]:
                primary_method = "lean4_constructive_derivation"
                primary_vtype = "formally_checked"
            elif ev_state["rust_current_receipt"]:
                primary_method = "rust_executable_verification"
                primary_vtype = "numerically_tested"
            elif ev_state["rust_execution_recorded"]:
                primary_method = "recorded_execution_check"
                primary_vtype = "execution_recorded"
            elif ev_state["rust_check_registered"]:
                primary_method = "registered_rust_check_unverified"
                primary_vtype = "rust_check_registered"
            else:
                primary_method = "stated_derivation"
                primary_vtype = "reported_by_source"

            grouping_origin = (
                "declared_derivation" if len(joint_derivation_premises) <= 1 else "structural_dag_inferred"
            )
            inference_steps.append(
                {
                    "step_id": f"step:{nid}:primary_derivation",
                    "conclusion_id": nid,
                    "conclusion_version": commit_sha,
                    "method": primary_method,
                    "grouping_origin": grouping_origin,
                    "applicable_terms": contract["holds_on"],
                    "jointly_required_premises": joint_derivation_premises,
                    "verification_type": primary_vtype,
                    "evidence_receipt": ev_state["lean_receipt"]
                    or (ev_state["gated_receipts"][0] if ev_state["gated_receipts"] else None),
                }
            )

        for idx_e, e in enumerate([x for x in inc_list if x.get("kind") in {"extends_to", "discharges"}], start=1):
            src_id = e["from"]
            src_ev = evidence_state_by_id.get(src_id, {})
            if src_ev.get("lean_receipt_verified"):
                ext_vtype = "formally_checked"
            elif src_ev.get("rust_current_receipt"):
                ext_vtype = "numerically_tested"
            elif src_ev.get("rust_execution_recorded"):
                ext_vtype = "execution_recorded"
            else:
                ext_vtype = "reported_by_source"
            inference_steps.append(
                {
                    "step_id": f"step:{nid}:{e.get('kind')}_{idx_e}_{src_id}",
                    "conclusion_id": nid,
                    "conclusion_version": commit_sha,
                    "method": f"edge_{e.get('kind')}",
                    "grouping_origin": "declared_derivation",
                    "applicable_terms": contract["holds_on"],
                    "jointly_required_premises": [
                        {
                            "premise_id": src_id,
                            "premise_version": commit_sha,
                            "edge_kind": e.get("kind"),
                            "is_jointly_required": True,
                            "note": e.get("reason") or e.get("note") or "",
                        }
                    ],
                    "verification_type": ext_vtype,
                    "evidence_receipt": src_ev.get("lean_receipt")
                    or (src_ev.get("gated_receipts", [None])[0] if src_ev.get("gated_receipts") else None),
                }
            )

        motivation_links = [
            {
                "from_id": e["from"],
                "from_version": commit_sha,
                "to_id": nid,
                "to_version": commit_sha,
                "kind": e.get("kind", "motivates_bridge"),
                "note": e.get("reason") or e.get("note") or "",
            }
            for e in inc_list
            if e.get("kind") not in {"derives", "supplies_terms", "extends_to", "discharges"}
        ]

        tax_obj = (taxonomy_by_id or {}).get(nid)
        tax_dict = tax_obj.to_dict() if tax_obj is not None else None

        content_for_hash = json.dumps(
            {
                "id": nid,
                "code": n.get("code", ""),
                "title": n.get("title", ""),
                "bucket": contract["bucket"],
                "status_detail": contract["status_detail"],
                "statement": stmt,
                **({"negative_witnesses": recorded_witnesses} if recorded_witnesses else {}),
                **({"subject_taxonomy": tax_dict} if tax_dict is not None else {}),
                "holds_on": contract["holds_on"],
                "discharged_by": contract["discharged_by"],
                "lean_theorems": arts.get("lean_theorems", []),
            },
            sort_keys=True,
            ensure_ascii=False,
        )
        card_content_sha256 = hashlib.sha256(content_for_hash.encode("utf-8")).hexdigest()

        tax_fields: dict[str, Any] = {}
        if tax_obj is not None and tax_dict is not None:
            tax_fields = {
                "subject_taxonomy": tax_dict,
                "primary_subject_key": tax_obj.primary_subject.key if tax_obj.primary_subject else "",
                "primary_subject_code": tax_obj.primary_subject.code if tax_obj.primary_subject else "",
                "claim_role": tax_obj.claim_role,
                "descriptive_slug": tax_obj.descriptive_slug,
            }

        cards.append(
            ResultCard(
                payload={
                    "result_id": nid,
                    "claim_version": commit_sha,
                    "content_sha256": card_content_sha256,
                    "code": n.get("code", ""),
                    "title": n.get("title", ""),
                    "layer": n.get("layer", ""),
                    "bucket": contract["bucket"],
                    "status_detail": contract["status_detail"],
                    "effective_status": contract["effective_status"],
                    "verification_types": ver_types,
                    "evidence_state": ev_state,
                    "tripartite_classification": ev_state["automated_tripartite_classification"],
                    "human_reviewed": ev_state["human_reviewed"],
                    "human_review_record": ev_state["human_review_record"],
                    "statement": stmt,
                    "holds_on": contract["holds_on"],
                    "holds_on_definitions": holds_on_defs,
                    "defines_terms": contract["defines_terms"],
                    "discharged_by": contract["discharged_by"],
                    "inference_steps": inference_steps,
                    "motivation_links": motivation_links,
                    "incoming_dependencies": [
                        {"from": e["from"], "kind": e.get("kind"), "note": e.get("reason") or e.get("note") or ""}
                        for e in in_edges.get(nid, [])
                    ],
                    "outgoing_dependencies": [
                        {"to": e["to"], "kind": e.get("kind"), "note": e.get("reason") or e.get("note") or ""}
                        for e in out_edges.get(nid, [])
                    ],
                    "lean_module": arts.get("lean_module"),
                    "lean_file": arts.get("lean_file"),
                    "lean_theorems": arts.get("lean_theorems", []),
                    "lean_receipt": arts.get("receipt_json"),
                    "rust_checks": arts.get("rust_checks", []),
                    "rust_modules": arts.get("rust_modules", []),
                    "doc_refs": arts.get("doc_refs", []),
                    "verification_mode": ev_state["gated_execution_summary"],
                    "receipt_binding_scope": ev_state["receipt_binding_scope"],
                    "counterexamples_and_excluded_scope": excluded_scope,
                    "negative_witnesses": recorded_witnesses,
                    "source_spans": [pointer for _, pointer in pointers],
                    **tax_fields,
                    "snapshot_revision": commit_sha,
                }
            )
        )
    return cards


def truncate_oversized_blob(
    raw_bytes: bytes,
    policy: BlobTruncationPolicy = BlobTruncationPolicy(),
) -> BlobTruncationMeta:
    """Apply >256 KB truncation with UTF-8-safe 8 KB head excerpt and SHA-256 CAS key."""
    return compute_blob_truncation(raw_bytes, policy=policy)


def evaluate_locator_health(
    locator: ArtifactLocator,
    tracked_set: set[str],
    reloc_map: dict[str, str],
    source_digest: Callable[[str], str],
    read_blob: Callable[[str], bytes] | None = None,
) -> tuple[LocatorHealthStatus, BlobTruncationMeta | None]:
    """Evaluate federated ArtifactLocator health and >256 KB truncation state against tracked blobs."""
    if isinstance(locator, LocalDiskLocator):
        resolved = reloc_map.get(locator.path, locator.path)
        if resolved not in tracked_set:
            return LocatorHealthStatus.MISSING, None
        meta: BlobTruncationMeta | None = None
        if read_blob is not None:
            meta = compute_blob_truncation(read_blob(resolved))
            if locator.content_sha256 and meta.content_sha256 != locator.content_sha256:
                return LocatorHealthStatus.HASH_MISMATCH, meta
            if meta.is_truncated:
                return LocatorHealthStatus.TRUNCATED, meta
        elif locator.content_sha256 and source_digest(resolved) != locator.content_sha256:
            return LocatorHealthStatus.HASH_MISMATCH, None
        return LocatorHealthStatus.PRESENT, meta

    if isinstance(locator, GitBlobLocator):
        resolved = reloc_map.get(locator.path, locator.path)
        if resolved not in tracked_set:
            return LocatorHealthStatus.MISSING, None
        if read_blob is not None:
            meta = compute_blob_truncation(read_blob(resolved))
            if meta.is_truncated:
                return LocatorHealthStatus.TRUNCATED, meta
            return LocatorHealthStatus.PRESENT, meta
        return LocatorHealthStatus.PRESENT, None

    if isinstance(locator, LeanDeclLocator):
        resolved = reloc_map.get(locator.file, locator.file)
        if resolved not in tracked_set:
            return LocatorHealthStatus.MISSING, None
        if locator.source_sha256 and source_digest(resolved) != locator.source_sha256:
            return LocatorHealthStatus.HASH_MISMATCH, None
        if locator.receipt_path:
            rec_resolved = reloc_map.get(locator.receipt_path, locator.receipt_path)
            if rec_resolved not in tracked_set:
                return LocatorHealthStatus.MISSING, None
        if read_blob is not None:
            meta = compute_blob_truncation(read_blob(resolved))
            if meta.is_truncated:
                return LocatorHealthStatus.TRUNCATED, meta
            return LocatorHealthStatus.PRESENT, meta
        return LocatorHealthStatus.PRESENT, None

    if isinstance(locator, RustCheckLocator):
        if locator.file:
            resolved = reloc_map.get(locator.file, locator.file)
            if resolved not in tracked_set:
                return LocatorHealthStatus.MISSING, None
        if locator.receipt_path:
            rec_resolved = reloc_map.get(locator.receipt_path, locator.receipt_path)
            if rec_resolved not in tracked_set:
                return LocatorHealthStatus.MISSING, None
            return LocatorHealthStatus.PRESENT, None
        return LocatorHealthStatus.UNVERIFIED_EXTERNAL, None

    if isinstance(locator, ObjectStorageLocator):
        if locator.byte_size is not None and locator.byte_size > BlobTruncationPolicy().max_inline_bytes:
            return LocatorHealthStatus.TRUNCATED, None
        return LocatorHealthStatus.UNVERIFIED_EXTERNAL, None

    if isinstance(
        locator,
        (VectorStoreLocator, PostgresPgvectorLocator, GraphDbLocator, ExternalUriLocator),
    ):
        return LocatorHealthStatus.UNVERIFIED_EXTERNAL, None

    return LocatorHealthStatus.UNVERIFIED_EXTERNAL, None


def resolve_v2_locators_for_target(
    target_kind: str,
    target_id: str,
    raw_locators: list[dict[str, Any]],
    tracked_set: set[str],
    reloc_map: dict[str, str],
    source_digest: Callable[[str], str],
    read_blob: Callable[[str], bytes] | None = None,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Parse and evaluate all ArtifactLocators for a node or edge doc, emitting locator rows + storage_objects."""
    locator_rows: list[dict[str, Any]] = []
    storage_rows: list[dict[str, Any]] = []
    for ordinal, raw_loc in enumerate(raw_locators):
        loc_res = parse_artifact_locator(raw_loc)
        if loc_res.is_err:
            locator_rows.append(
                {
                    "target_kind": target_kind,
                    "target_id": target_id,
                    "locator_ordinal": ordinal,
                    "kind": str(raw_loc.get("kind", "unknown")) if isinstance(raw_loc, dict) else "unknown",
                    "role": str(raw_loc.get("role", "unknown")) if isinstance(raw_loc, dict) else "unknown",
                    "locator_payload": raw_loc if isinstance(raw_loc, dict) else {},
                    "health_status": LocatorHealthStatus.MISSING.value,
                    "content_sha256": None,
                    "is_truncated": False,
                    "body_omitted": False,
                    "head_excerpt": None,
                    "byte_size": None,
                    "storage_key": None,
                }
            )
            continue
        loc = loc_res.unwrap()
        health, meta = evaluate_locator_health(
            loc,
            tracked_set=tracked_set,
            reloc_map=reloc_map,
            source_digest=source_digest,
            read_blob=read_blob,
        )
        content_sha = meta.content_sha256 if meta is not None else getattr(loc, "content_sha256", None) or getattr(
            loc, "source_sha256", None
        ) or getattr(loc, "bound_sha256", None) or getattr(loc, "cached_cas_sha256", None)
        locator_rows.append(
            {
                "target_kind": target_kind,
                "target_id": target_id,
                "locator_ordinal": ordinal,
                "kind": loc.kind,
                "role": loc.role,
                "locator_payload": loc.to_dict(),
                "health_status": health.value,
                "content_sha256": content_sha,
                "is_truncated": meta.is_truncated if meta is not None else False,
                "body_omitted": meta.body_omitted if meta is not None else False,
                "head_excerpt": meta.head_excerpt if meta is not None else None,
                "byte_size": meta.byte_size if meta is not None else getattr(loc, "byte_size", None),
                "storage_key": meta.storage_key if meta is not None else getattr(loc, "storage_key", None),
            }
        )
        if meta is not None:
            orig_path = getattr(loc, "path", None) or getattr(loc, "file", None) or target_id
            storage_rows.append(
                {
                    "object_sha256": meta.content_sha256,
                    "storage_key": meta.storage_key,
                    "original_path": orig_path,
                    "media_type": "text/plain",
                    "size_bytes": meta.byte_size,
                    "source_category": "dag_v2_locator",
                    "body_omitted": meta.body_omitted,
                    "is_truncated": meta.is_truncated,
                    "head_excerpt": meta.head_excerpt,
                    "head_excerpt_bytes": meta.head_excerpt_bytes,
                }
            )
    return locator_rows, storage_rows
