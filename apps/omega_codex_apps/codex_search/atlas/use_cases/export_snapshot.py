"""Use case for exporting a Git snapshot into Research Memory JSONL/TSV/summary artifacts."""

from __future__ import annotations

from collections import defaultdict
from functools import cache
import hashlib
import json
from pathlib import PurePosixPath
import re
from typing import Any, Callable

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.models import Sha256Digest
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.ports import ExportBundleWriterPort, GitRepositoryPort
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services import (
    CARD_FIELDS,
    add_source_pointer,
    build_claim_contract,
    build_result_cards,
    canonical_claim,
    card_fields,
    classify_section_claims,
    classify_source_file,
    dag_source_lines,
    normalize_claim_token,
    parse_atlas_relocations_tsv,
    parse_subject_taxonomy,
    resolve_evidence_state,
    resolve_v2_locators_for_target,
    section_witnesses,
    slugify,
    split_markdown_sections,
    split_section_into_bounded_chunks,
)


class ExportSnapshotUseCase:
    """Export committed DAG, prose, and cited code sources to a verified snapshot bundle."""

    def __init__(self, git: GitRepositoryPort, writer: ExportBundleWriterPort) -> None:
        self._git = git
        self._writer = writer

    def execute(
        self,
        revision: str,
        out_dir: Any,
        max_chunk_words: int = 320,
        include_code_and_experiments: bool = True,
        markdown_only: bool = False,
    ) -> Result[dict[str, Any], Refusal]:
        rev_res = self._git.resolve_commit(revision)
        if rev_res.is_err:
            return Err(rev_res.unwrap_err())
        commit_sha = rev_res.unwrap()

        with self._git.open_snapshot_blobs(commit_sha) as blobs_res:
            if blobs_res.is_err:
                return Err(blobs_res.unwrap_err())
            blobs, read_blob = blobs_res.unwrap()
            return self.export_from_blobs(
                commit_sha=commit_sha,
                blobs=blobs,
                read_blob=read_blob,
                out_dir=out_dir,
                max_chunk_words=max_chunk_words,
                include_code_and_experiments=include_code_and_experiments,
                markdown_only=markdown_only,
            )

    def export_from_blobs(
        self,
        commit_sha: str,
        blobs: dict[str, bytes],
        read_blob: Callable[[str], bytes],
        out_dir: Any,
        max_chunk_words: int = 320,
        include_code_and_experiments: bool = True,
        markdown_only: bool = False,
    ) -> Result[dict[str, Any], Refusal]:
        @cache
        def git_show_json(path: str) -> dict[str, Any] | None:
            return json.loads(read_blob(path)) if path in blobs else None

        @cache
        def source_digest(path: str) -> str:
            return hashlib.sha256(read_blob(path)).hexdigest()

        @cache
        def git_blob_oid(path: str) -> str:
            raw_oid = blobs.get(path, b"")
            if len(raw_oid) == 40:
                try:
                    int(raw_oid.decode("ascii"), 16)
                    return raw_oid.decode("ascii").lower()
                except ValueError:
                    pass
            raw_bytes = read_blob(path)
            return hashlib.sha1(f"blob {len(raw_bytes)}\0".encode("ascii") + raw_bytes).hexdigest()

        dag_path = "dag/derivation_dag.json"
        dag_raw = read_blob(dag_path) if dag_path in blobs else b"null"
        dag = json.loads(dag_raw)
        if not isinstance(dag, dict) or not isinstance(dag.get("nodes"), list):
            return Err(Refusal(AtlasErrorCode.INVALID_DAG_SCHEMA, "Snapshot lacks a valid dag/derivation_dag.json"))
        audit = git_show_json("dag/tripartite_correspondence_audit.json") or {}
        reloc_map = dict(git_show_json("dag/derivations/lean_receipt_relocations.json") or {})
        tracked_set = set(blobs)
        if "dag/taxonomy/atlas_relocations.tsv" in blobs:
            atlas_relocs_txt = read_blob("dag/taxonomy/atlas_relocations.tsv").decode("utf-8", errors="replace")
            for reg_p, cur_p in parse_atlas_relocations_tsv(
                atlas_relocs_txt, tracked_set=tracked_set, git_blob_oid_hex=git_blob_oid
            ).items():
                reloc_map.setdefault(reg_p, cur_p)

        taxonomy_by_id = None
        if "dag/taxonomy/dag_subjects.tsv" in blobs and "dag/taxonomy/vocabulary.json" in blobs:
            vocab_raw = json.loads(read_blob("dag/taxonomy/vocabulary.json"))
            subj_tsv = read_blob("dag/taxonomy/dag_subjects.tsv").decode("utf-8", errors="replace")
            extensions_raw: list[list[dict[str, Any]]] = []
            for p in sorted(blobs):
                if p.startswith("dag/taxonomy/vocabulary_extensions/") and p.endswith(".json"):
                    ext_data = json.loads(read_blob(p))
                    if isinstance(ext_data, list):
                        extensions_raw.append(ext_data)
            if isinstance(vocab_raw, list):
                taxonomy_by_id = parse_subject_taxonomy(subj_tsv, vocab_raw, extensions_raw)

        # Auto-detect DAG v2 sharded store when present while preserving v1 fallback
        has_dag_v2 = "dag/v2/manifest.json" in blobs
        v2_nodes_by_id: dict[str, dict[str, Any]] = {}
        v2_edges_list: list[dict[str, Any]] = []
        v2_terms_docs_by_id: dict[str, dict[str, Any]] = {}
        v2_receipts_list: list[dict[str, Any]] = []
        v2_subject_systems: list[dict[str, Any]] = []
        if "dag/taxonomy/subject_systems.json" in blobs:
            sys_raw = json.loads(read_blob("dag/taxonomy/subject_systems.json"))
            if isinstance(sys_raw, list):
                v2_subject_systems = [s for s in sys_raw if isinstance(s, dict)]
        if has_dag_v2:
            for p in sorted(blobs):
                if p.startswith("dag/v2/nodes/") and p.endswith(".json"):
                    node_obj = json.loads(read_blob(p))
                    if isinstance(node_obj, dict) and node_obj.get("id"):
                        v2_nodes_by_id[str(node_obj["id"])] = node_obj
                elif p.startswith("dag/v2/edges/") and p.endswith(".json"):
                    edge_obj = json.loads(read_blob(p))
                    if isinstance(edge_obj, dict) and edge_obj.get("edge_id"):
                        v2_edges_list.append(edge_obj)
                elif p.startswith("dag/v2/terms_docs/") and p.endswith(".json"):
                    doc_obj = json.loads(read_blob(p))
                    if isinstance(doc_obj, dict) and doc_obj.get("doc_id"):
                        v2_terms_docs_by_id[str(doc_obj["doc_id"])] = doc_obj
                elif p.startswith("dag/v2/receipts/gates/") and p.endswith(".json"):
                    rec_obj = json.loads(read_blob(p))
                    if isinstance(rec_obj, dict) and rec_obj.get("target_id"):
                        v2_receipts_list.append(rec_obj)

        nodes_by_id = {n["id"]: n for n in dag.get("nodes", [])}
        audit_by_id = {n["id"]: n for n in audit.get("nodes", [])}

        in_edges: dict[str, list[dict[str, Any]]] = defaultdict(list)
        out_edges: dict[str, list[dict[str, Any]]] = defaultdict(list)
        for e in dag.get("edges", []):
            in_edges[e["to"]].append(e)
            out_edges[e["from"]].append(e)

        term_definitions: dict[str, list[str]] = defaultdict(list)
        for n in dag.get("nodes", []):
            for t in n.get("defines_terms", []):
                term_definitions[t].append(n["id"])

        reloc_rev: dict[str, list[str]] = defaultdict(list)
        for k, v in reloc_map.items():
            reloc_rev[v].append(k)

        source_spans: dict[str, list[Any]] = defaultdict(list)
        witnesses: dict[str, list[dict[str, Any]]] = defaultdict(list)
        file_owners: dict[str, set[str]] = defaultdict(set)
        cited_code_paths: set[str] = set()
        for n in dag.get("nodes", []):
            nid = n["id"]
            arts = n.get("artifacts", {})
            for d in arts.get("doc_refs", []):
                file_owners[d].add(nid)
                file_owners[reloc_map.get(d, d)].add(nid)
            if arts.get("derivation_md"):
                dm = arts["derivation_md"]
                file_owners[dm].add(nid)
                file_owners[reloc_map.get(dm, dm)].add(nid)
            if arts.get("lean_file"):
                file_owners[arts["lean_file"]].add(nid)
                cited_code_paths.add(arts["lean_file"])
            for rc in arts.get("rust_checks", []):
                file_owners[rc].add(nid)
                cited_code_paths.add(rc)
            for rm in arts.get("rust_modules", []):
                file_owners[rm].add(nid)
                cited_code_paths.add(rm)
            if arts.get("receipt_json"):
                r = arts["receipt_json"]
                file_owners[r].add(nid)
                for orig in reloc_rev.get(r, []):
                    file_owners[orig].add(nid)

        target_entries: list[tuple[str, bytes]] = []
        for path, blob_sha in blobs.items():
            p_low = path.lower()
            if path.startswith("dag/derivations/") and p_low.endswith(".md"):
                target_entries.append((path, blob_sha))
            elif not markdown_only and include_code_and_experiments:
                if (path.startswith(("experiments/", "atlas/")) and p_low.endswith(".md")) or (
                    path in cited_code_paths and p_low.endswith((".lean", ".rs", ".py", ".agda"))
                ):
                    target_entries.append((path, blob_sha))
        target_entries.sort(key=lambda x: x[0])

        evidence_state_by_id = {
            nid: resolve_evidence_state(
                nid=nid,
                nodes_by_id=nodes_by_id,
                audit_by_id=audit_by_id,
                in_edges=in_edges,
                tracked_set=tracked_set,
                reloc_map=reloc_map,
                git_json_loader=git_show_json,
                source_digest=source_digest,
            ).to_dict()
            for nid in nodes_by_id
        }

        paths_by_blob: dict[bytes, list[str]] = defaultdict(list)
        for path, blob in target_entries:
            paths_by_blob[blob].append(path)

        seen_doc_ids: set[str] = set()
        seen_section_ids: set[str] = set()
        seen_chunk_ids: set[str] = set()

        total_sections = 0
        total_chunks = 0
        manifest_rows: list[dict[str, Any]] = []
        category_counts: dict[str, int] = defaultdict(int)

        with self._writer.open_export_streams(out_dir) as streams:
            for path, blob in target_entries:
                raw = read_blob(path)
                h = Sha256Digest.of_bytes(raw).value
                owners = sorted(file_owners.get(path, set()))
                classification = classify_source_file(path, owners, nodes_by_id)
                source_category, role, edition, file_status, disposition = classification.as_tuple()
                category_counts[source_category] += 1

                dup_group = paths_by_blob[blob]
                canonical_dup = dup_group[0]
                alias_target = None
                if path != canonical_dup:
                    canon_owners = sorted(file_owners.get(canonical_dup, set()))
                    canon_edition = classify_source_file(canonical_dup, canon_owners, nodes_by_id).edition
                    if owners == canon_owners and edition == canon_edition:
                        alias_target = canonical_dup

                doc_id = f"doc:{path}"
                if doc_id in seen_doc_ids:
                    return Err(Refusal(AtlasErrorCode.DUPLICATE_IDENTIFIER, f"Duplicate doc_id detected: {doc_id}"))
                seen_doc_ids.add(doc_id)

                text_str = raw.decode("utf-8", errors="replace")
                source_lines = text_str.splitlines() if edition == "active_codex" and role == "derivation_text" else []

                if not text_str.strip():
                    manifest_rows.append(
                        {
                            "path": path,
                            "doc_id": doc_id,
                            "snapshot_revision": commit_sha,
                            "source_blob_sha256": h,
                            "source_category": source_category,
                            "role": role,
                            "owners": owners,
                            "edition": edition,
                            "file_status": file_status,
                            "disposition": "excluded_empty_file",
                            "exported_section_count": 0,
                            "exported_chunk_count": 0,
                            "alias_target": None,
                            "exclusion_reason": "Empty file (0 non-whitespace bytes)",
                        }
                    )
                    continue

                if alias_target is not None:
                    manifest_rows.append(
                        {
                            "path": path,
                            "doc_id": doc_id,
                            "snapshot_revision": commit_sha,
                            "source_blob_sha256": h,
                            "source_category": source_category,
                            "role": role,
                            "owners": owners,
                            "edition": edition,
                            "file_status": file_status,
                            "disposition": "aliased_byte_identical_copy",
                            "exported_section_count": 0,
                            "exported_chunk_count": 0,
                            "alias_target": alias_target,
                            "exclusion_reason": None,
                        }
                    )
                    continue

                posix_path = PurePosixPath(path)
                ext = posix_path.suffix.lower()
                if ext in {".lean", ".rs", ".py", ".agda"}:
                    lang = {".lean": "lean", ".rs": "rust", ".py": "python", ".agda": "agda"}[ext]
                    raw_sections = [
                        {
                            "heading_path": [f"{posix_path.name} ({lang} source)"],
                            "heading": f"{posix_path.name} ({lang} source)",
                            "line_span": [1, len(text_str.splitlines()) or 1],
                            "body": f"```{lang}\n{text_str.strip()}\n```",
                        }
                    ]
                else:
                    raw_sections = [s.to_dict() for s in split_markdown_sections(text_str)]

                exported_sec_count = 0
                exported_chk_count = 0

                for sec_idx, sec in enumerate(raw_sections, start=1):
                    heading_slug = slugify("-".join(sec["heading_path"]))
                    section_id = f"sec:{path}#s{sec_idx:04d}"
                    if section_id in seen_section_ids:
                        return Err(
                            Refusal(AtlasErrorCode.DUPLICATE_IDENTIFIER, f"Duplicate section_id detected: {section_id}")
                        )
                    seen_section_ids.add(section_id)

                    sec_claims = classify_section_claims(
                        sec["heading_path"], sec["body"], owners, path, nodes_by_id
                    )
                    doc_owner_claims, asserted_claims, mentioned_claims, section_status = sec_claims.as_tuple()

                    if edition == "active_codex" and role == "derivation_text" and path.startswith("dag/derivations/"):
                        heading_id = canonical_claim(sec["heading_path"])
                        if len(asserted_claims) == 1:
                            rid = asserted_claims[0]
                            if rid == heading_id or rid in owners:
                                start, end = sec["line_span"]
                                canonical = rid == heading_id and tuple(card_fields(sec)) == CARD_FIELDS
                                rank = (0 if canonical else 1, rid != heading_id, rid not in owners, path, start)
                                pointer = {
                                    "source_path": path,
                                    "source_blob_sha256": h,
                                    "line_span": [start, min(end, start + 89)],
                                    "kind": "canonical_card" if canonical else "asserted_section",
                                }
                                add_source_pointer(source_spans, rid, rank, pointer)
                                named_ancestor = any(
                                    canonical_claim([label]) == rid for label in sec["heading_path"]
                                )
                                sole_owner = list(owners) == [rid] and not mentioned_claims
                                if named_ancestor or sole_owner:
                                    witnesses[rid].extend(section_witnesses(sec, path, h, source_lines))

                        pending = set(owners).intersection(mentioned_claims)
                        if pending:
                            first, last = sec["line_span"]
                            for number, line in enumerate(source_lines[first - 1 : last], first):
                                for match in re.finditer(r"\b(DER|OWE|IMG|TFQ)[-_](\d{1,5})\b", line, re.IGNORECASE):
                                    rid = normalize_claim_token(*match.groups())
                                    if rid not in pending:
                                        continue
                                    pending.remove(rid)
                                    pointer = {
                                        "kind": "registered_mention",
                                        "source_path": path,
                                        "source_blob_sha256": h,
                                        "line_span": [number, number],
                                    }
                                    add_source_pointer(source_spans, rid, (3, True, True, path, number), pointer)
                                if not pending:
                                    break

                    relevant_cids: list[str] = []
                    owner_subset = doc_owner_claims if len(doc_owner_claims) <= 8 else []
                    for c in asserted_claims + mentioned_claims + owner_subset:
                        if c not in relevant_cids:
                            relevant_cids.append(c)

                    claims_by_id = {
                        cid: build_claim_contract(
                            cid, nodes_by_id, audit_by_id, in_edges, evidence_state_by_id
                        ).to_dict()
                        for cid in relevant_cids
                    }

                    asserted_holds_on: list[str] = []
                    for cid in asserted_claims:
                        for t in claims_by_id[cid]["holds_on"]:
                            if t not in asserted_holds_on:
                                asserted_holds_on.append(t)

                    asserted_evidence: list[str] = []
                    for cid in (asserted_claims or owner_subset):
                        for ev in claims_by_id[cid]["evidence_refs"]:
                            if ev not in asserted_evidence:
                                asserted_evidence.append(ev)

                    asserted_banner_parts: list[str] = []
                    for cid in asserted_claims[:8]:
                        cc = claims_by_id[cid]
                        t_str = ",".join(cc["holds_on"]) if cc["holds_on"] else "[]"
                        d_str = f" -> discharged_by:{','.join(cc['discharged_by'])}" if cc["discharged_by"] else ""
                        asserted_banner_parts.append(
                            f"{cid} ({cc['bucket']}:{cc['status_detail']}{d_str} | holds_on:{t_str})"
                        )
                    asserted_banner = "; ".join(asserted_banner_parts) if asserted_banner_parts else "none"
                    mentioned_banner = ", ".join(mentioned_claims[:10]) if mentioned_claims else "none"

                    heading_context = " > ".join(sec["heading_path"])
                    embedding_header = (
                        f"[Source: {path} | Heading: {heading_context} | "
                        f"Category: {source_category} | Edition: {edition} | Role: {role} | "
                        f"Section Status: {section_status} | Asserted Claims: {asserted_banner} | "
                        f"Mentioned Claims: {mentioned_banner}]\n\n"
                    )
                    embedding_text = embedding_header + sec["body"]
                    embedding_text_sha256 = hashlib.sha256(embedding_text.encode("utf-8")).hexdigest()
                    record_payload = f"{commit_sha}:{h}:{section_id}:{section_status}:{embedding_text_sha256}"
                    record_sha256 = hashlib.sha256(record_payload.encode("utf-8")).hexdigest()

                    brief_heading = " ".join(heading_context.split()[:16])
                    chunk_header = (
                        f"[Source: {path} | Heading: {brief_heading} | Edition: {edition} | "
                        f"Section Status: {section_status} | Claims: {','.join(asserted_claims[:8]) or 'none'} | "
                        f"Terms: {','.join(asserted_holds_on[:8]) or 'none'}]"
                    )
                    header_words = len(chunk_header.split())
                    max_body_words = max(20, max_chunk_words - header_words)

                    child_chunks = [
                        ch.to_dict()
                        for ch in split_section_into_bounded_chunks(
                            body=sec["body"],
                            sec_line_start=sec["line_span"][0],
                            max_body_words=max_body_words,
                        )
                    ]
                    child_chunk_ids = [
                        f"chk:{path}#s{sec_idx:04d}:c{c_idx:03d}" for c_idx in range(1, len(child_chunks) + 1)
                    ]

                    sec_record = {
                        "doc_id": doc_id,
                        "section_id": section_id,
                        "section_ordinal": sec_idx,
                        "heading_slug": heading_slug,
                        "snapshot_revision": commit_sha,
                        "source_revision": commit_sha,
                        "source_path": path,
                        "source_blob_sha256": h,
                        "source_category": source_category,
                        "heading_path": sec["heading_path"],
                        "line_span": sec["line_span"],
                        "role": role,
                        "edition": edition,
                        "file_status": file_status,
                        "section_status": section_status,
                        "dag_status": section_status,
                        "document_owner_claims": doc_owner_claims[:25],
                        "document_owner_claims_count": len(doc_owner_claims),
                        "asserted_claims": asserted_claims,
                        "mentioned_claims": mentioned_claims,
                        "claim_ids": asserted_claims if asserted_claims else mentioned_claims,
                        "claims_by_id": claims_by_id,
                        "holds_on": asserted_holds_on,
                        "evidence_refs": asserted_evidence,
                        "child_chunk_ids": child_chunk_ids,
                        "word_count": len(sec["body"].split()),
                        "embedding_text_sha256": embedding_text_sha256,
                        "content_sha256": embedding_text_sha256,
                        "record_sha256": record_sha256,
                        "raw_body": sec["body"],
                        "text": embedding_text,
                    }
                    streams.write_section(json.dumps(sec_record, ensure_ascii=False, sort_keys=True) + "\n")
                    exported_sec_count += 1
                    total_sections += 1

                    for c_idx, (cid_str, c_info) in enumerate(zip(child_chunk_ids, child_chunks), start=1):
                        if cid_str in seen_chunk_ids:
                            return Err(
                                Refusal(AtlasErrorCode.DUPLICATE_IDENTIFIER, f"Duplicate chunk_id detected: {cid_str}")
                            )
                        seen_chunk_ids.add(cid_str)

                        c_body = c_info["body"]
                        c_span = c_info["line_span"]
                        chunk_embedding_text = f"{chunk_header}\n\n{c_body}"
                        chk_emb_sha = hashlib.sha256(chunk_embedding_text.encode("utf-8")).hexdigest()
                        chk_rec_sha = hashlib.sha256(
                            f"{commit_sha}:{h}:{cid_str}:{chk_emb_sha}".encode("utf-8")
                        ).hexdigest()

                        chk_record = {
                            "chunk_id": cid_str,
                            "parent_section_id": section_id,
                            "doc_id": doc_id,
                            "chunk_ordinal": c_idx,
                            "total_chunks_in_section": len(child_chunks),
                            "is_continuation": c_info["is_continuation"],
                            "continuation_of_chunk": child_chunk_ids[c_idx - 2] if c_idx > 1 else None,
                            "snapshot_revision": commit_sha,
                            "source_path": path,
                            "source_blob_sha256": h,
                            "source_category": source_category,
                            "heading_path": sec["heading_path"],
                            "line_span": c_span,
                            "section_line_span": sec["line_span"],
                            "role": role,
                            "edition": edition,
                            "section_status": section_status,
                            "asserted_claims": asserted_claims,
                            "mentioned_claims": mentioned_claims,
                            "claims_by_id": {k: claims_by_id[k] for k in asserted_claims if k in claims_by_id},
                            "holds_on": asserted_holds_on,
                            "body_word_count": len(c_body.split()),
                            "word_count": len(chunk_embedding_text.split()),
                            "embedding_text_sha256": chk_emb_sha,
                            "record_sha256": chk_rec_sha,
                            "raw_body": c_body,
                            "text": chunk_embedding_text,
                        }
                        streams.write_chunk(json.dumps(chk_record, ensure_ascii=False, sort_keys=True) + "\n")
                        exported_chk_count += 1
                        total_chunks += 1

                manifest_rows.append(
                    {
                        "path": path,
                        "doc_id": doc_id,
                        "snapshot_revision": commit_sha,
                        "source_blob_sha256": h,
                        "source_category": source_category,
                        "role": role,
                        "owners": owners,
                        "edition": edition,
                        "file_status": file_status,
                        "disposition": disposition,
                        "exported_section_count": exported_sec_count,
                        "exported_chunk_count": exported_chk_count,
                        "alias_target": None,
                        "exclusion_reason": None,
                    }
                )

            dag_digest = hashlib.sha256(dag_raw).hexdigest()
            for rid, kind, line in dag_source_lines(dag_raw):
                pointer = {
                    "kind": kind,
                    "source_path": dag_path,
                    "source_blob_sha256": dag_digest,
                    "line_span": [line, line],
                }
                add_source_pointer(source_spans, rid, (2, False, False, dag_path, line), pointer)

            cards = build_result_cards(
                dag=dag,
                nodes_by_id=nodes_by_id,
                audit_by_id=audit_by_id,
                in_edges=in_edges,
                out_edges=out_edges,
                term_definitions=term_definitions,
                evidence_state_by_id=evidence_state_by_id,
                commit_sha=commit_sha,
                source_spans=source_spans,
                witnesses=witnesses,
                taxonomy_by_id=taxonomy_by_id,
            )
            for card in cards:
                card_dict = card.to_dict()
                v2_node = v2_nodes_by_id.get(card.result_id)
                if v2_node is not None:
                    card_dict["outgoing_edge_ids"] = list(v2_node.get("outgoing_edge_ids") or ())
                    card_dict["incoming_edge_ids"] = list(v2_node.get("incoming_edge_ids") or ())
                    card_dict["gate_status"] = str(v2_node.get("gate_status", "LEGACY_UNATTESTED"))
                    card_dict["statement_sha256"] = v2_node.get("statement_sha256")
                    card_dict["revision"] = int(v2_node.get("revision", 1))
                    card_dict["artifacts"] = list(v2_node.get("artifacts") or ())
                streams.write_card(json.dumps(card_dict, ensure_ascii=False, sort_keys=True) + "\n")

            if hasattr(streams, "write_v2_record") and (has_dag_v2 or v2_subject_systems):
                seen_storage_shas: set[str] = set()
                for sys_row in v2_subject_systems:
                    streams.write_v2_record(
                        "subject_systems",
                        json.dumps(sys_row, ensure_ascii=False, sort_keys=True) + "\n",
                    )
                for edge_obj in v2_edges_list:
                    streams.write_v2_record(
                        "edge_transitions",
                        json.dumps({**edge_obj, "snapshot_revision": commit_sha}, ensure_ascii=False, sort_keys=True)
                        + "\n",
                    )
                    for doc_ref in edge_obj.get("edge_terms_docs") or ():
                        doc_dict = (
                            doc_ref
                            if isinstance(doc_ref, dict)
                            else v2_terms_docs_by_id.get(str(doc_ref))
                        )
                        if isinstance(doc_dict, dict):
                            streams.write_v2_record(
                                "edge_terms_docs",
                                json.dumps(
                                    {
                                        **doc_dict,
                                        "edge_id": edge_obj["edge_id"],
                                        "snapshot_revision": commit_sha,
                                    },
                                    ensure_ascii=False,
                                    sort_keys=True,
                                )
                                + "\n",
                            )
                            loc_rows, sto_rows = resolve_v2_locators_for_target(
                                target_kind="edge_terms_doc",
                                target_id=str(doc_dict.get("doc_id", "")),
                                raw_locators=list(doc_dict.get("witness_locators") or ()),
                                tracked_set=tracked_set,
                                reloc_map=reloc_map,
                                source_digest=source_digest,
                                read_blob=read_blob,
                            )
                            for lr in loc_rows:
                                streams.write_v2_record(
                                    "artifact_locators",
                                    json.dumps({**lr, "snapshot_revision": commit_sha}, ensure_ascii=False, sort_keys=True)
                                    + "\n",
                                )
                            for sr in sto_rows:
                                if sr["object_sha256"] not in seen_storage_shas:
                                    seen_storage_shas.add(sr["object_sha256"])
                                    streams.write_v2_record(
                                        "storage_objects",
                                        json.dumps(sr, ensure_ascii=False, sort_keys=True) + "\n",
                                    )
                for nid_v2, node_obj in sorted(v2_nodes_by_id.items()):
                    loc_rows, sto_rows = resolve_v2_locators_for_target(
                        target_kind="node",
                        target_id=nid_v2,
                        raw_locators=list(node_obj.get("artifacts") or ()),
                        tracked_set=tracked_set,
                        reloc_map=reloc_map,
                        source_digest=source_digest,
                        read_blob=read_blob,
                    )
                    for lr in loc_rows:
                        streams.write_v2_record(
                            "artifact_locators",
                            json.dumps({**lr, "snapshot_revision": commit_sha}, ensure_ascii=False, sort_keys=True)
                            + "\n",
                        )
                    for sr in sto_rows:
                        if sr["object_sha256"] not in seen_storage_shas:
                            seen_storage_shas.add(sr["object_sha256"])
                            streams.write_v2_record(
                                "storage_objects",
                                json.dumps(sr, ensure_ascii=False, sort_keys=True) + "\n",
                            )
                for rec_obj in v2_receipts_list:
                    streams.write_v2_record(
                        "gate_receipts",
                        json.dumps({**rec_obj, "snapshot_revision": commit_sha}, ensure_ascii=False, sort_keys=True)
                        + "\n",
                    )
            for row in manifest_rows:
                streams.write_manifest_jsonl(json.dumps(row, ensure_ascii=False, sort_keys=True) + "\n")
            streams.write_manifest_tsv_header(
                [
                    "path",
                    "doc_id",
                    "snapshot_revision",
                    "source_blob_sha256",
                    "source_category",
                    "role",
                    "owners",
                    "edition",
                    "file_status",
                    "disposition",
                    "exported_section_count",
                    "exported_chunk_count",
                    "alias_target",
                    "exclusion_reason",
                ]
            )
            for r in manifest_rows:
                streams.write_manifest_tsv_row(
                    [
                        r["path"],
                        r["doc_id"],
                        r["snapshot_revision"],
                        r["source_blob_sha256"],
                        r["source_category"],
                        r["role"],
                        ",".join(r["owners"]),
                        r["edition"],
                        r["file_status"],
                        r["disposition"],
                        r["exported_section_count"],
                        r["exported_chunk_count"],
                        r["alias_target"] or "",
                        r["exclusion_reason"] or "",
                    ]
                )

            digests = streams.finalize_digests()
            v2_digests = digests.get("v2_sha256", {})
            summary: dict[str, Any] = {
                "embedding_text_format": "semantic_header_v2",
                "snapshot_revision": commit_sha,
                "declared_input_scope": (
                    "tracked_markdown_under_dag_derivations_only"
                    if markdown_only
                    else "dag_derivations_md_plus_atlas_experiments_and_dag_cited_lean_rust_python_sources"
                ),
                "max_chunk_words": max_chunk_words,
                "total_target_files": len(target_entries),
                "manifest_rows": len(manifest_rows),
                "exported_files": sum(1 for r in manifest_rows if r["exported_section_count"] > 0),
                "aliased_files": sum(1 for r in manifest_rows if r["alias_target"]),
                "excluded_files": sum(1 for r in manifest_rows if r["exclusion_reason"]),
                "source_category_file_counts": dict(sorted(category_counts.items())),
                "total_exported_sections": total_sections,
                "total_exported_chunks": total_chunks,
                "total_result_cards": len(cards),
                "classified_subject_cards": sum(1 for c in cards if c.subject_taxonomy is not None),
                "sections_jsonl_sha256": digests["sections"],
                "chunks_jsonl_sha256": digests["chunks"],
                "result_cards_jsonl_sha256": digests["cards"],
                "manifest_jsonl_sha256": digests["manifest"],
                "dag_schema_version": "2.0.0" if has_dag_v2 else "1.0.0",
                "v2_edge_count": len(v2_edges_list),
                "v2_terms_doc_count": len(v2_terms_docs_by_id),
                "v2_subject_system_count": len(v2_subject_systems),
            }
            if has_dag_v2 or v2_digests:
                summary["v2_sha256"] = dict(v2_digests)
            streams.write_summary(summary)
        return Ok(summary)
