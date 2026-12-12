"""Deterministic v1 -> v2 migrator for the Omega Codex Derivation DAG.

Reads `dag/derivation_dag.json` (1.0.0) and `dag/taxonomy/` metadata without
mutating any v1 files, and emits the sharded, doubly-linked, fail-closed
`dag/v2/` store (`schema_version: "2.0.0"`) plus a deterministic migration
receipt (`dag/v2/receipts/migration_v1_to_v2_receipt.json`).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import posixpath
import re
import tomllib
from pathlib import Path
from typing import Any


SCHEMA_VERSION = "2.0.0"
MAX_STEM_CHARS = 80
ALLOWED_SUBJECT_ROLES = {"primary", "secondary"}
STATUS_ROLES = {
    "OPEN_PROOF_OBLIGATION": "open-obligation",
    "PRICED_PROOF_OBLIGATION": "open-obligation",
    "DISCHARGED_PROOF_OBLIGATION": "obligation-record",
    "SUPPLIED_HOST_TERMS": "supplied-terms",
    "UNFREEZING_CHOICE": "design-choice",
    "ARCHIVED_UNREPLAYED_PAPER": "archive-record",
    "UNRECONSTRUCTED_EMPIRICAL_WORKFLOW": "empirical-workflow",
    "PLANNED_STAGE": "planned-target",
}
URL_RE = re.compile(r"https?://[^\s)\]>\"']+")
DIAG_RE = re.compile(r"^([^#\s]+)#([^\s(]+)(?:\s*\((.+)\))?$")
SAFE_STEM_RE = re.compile(r"[^a-z0-9_-]+")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_text(text: str) -> str:
    return sha256_bytes(text.encode("utf-8"))


def canonical_json_bytes(obj: Any) -> bytes:
    """Serialize obj deterministically with sorted keys and compact UTF-8 JSON."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def write_canonical_json(path: Path, obj: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    path.write_text(text, encoding="utf-8", newline="\n")


def shard_prefix(identifier: str) -> str:
    return sha256_text(identifier)[:2]


def fs_stem(identifier: str) -> str:
    """Convert any logical ID (including EDGE::<from>::<kind>::<to>) into a Windows-safe lowercase stem."""
    lowered = identifier.lower().replace("::", "__").replace(":", "__")
    cleaned = SAFE_STEM_RE.sub("_", lowered).strip("_")
    if not cleaned:
        cleaned = "id"
    if len(cleaned) > MAX_STEM_CHARS:
        digest = sha256_text(identifier)[:12]
        cleaned = f"{cleaned[:64].rstrip('_')}_{digest}"
    return cleaned


def node_rel_path(node_id: str) -> str:
    return f"nodes/{shard_prefix(node_id)}/{fs_stem(node_id)}.json"


def edge_rel_path(edge_id: str) -> str:
    return f"edges/{shard_prefix(edge_id)}/{fs_stem(edge_id)}.json"


def terms_doc_rel_path(doc_id: str) -> str:
    return f"terms_docs/{shard_prefix(doc_id)}/{fs_stem(doc_id)}.json"


def compute_doc_sha256(doc: dict[str, Any]) -> str:
    """Compute canonical doc_sha256 over the attested fields of EdgeTermsDoc."""
    payload = {
        "doc_id": doc["doc_id"],
        "title": doc["title"],
        "rule_ids": doc["rule_ids"],
        "terms_applied": doc["terms_applied"],
        "rationale": doc["rationale"],
        "countermodels_and_excluded_scope": doc["countermodels_and_excluded_scope"],
        "witness_locators": doc["witness_locators"],
    }
    return sha256_bytes(canonical_json_bytes(payload))


CargoTargets = dict[str, tuple[str, str]]


def cargo_check_targets(repo_root: Path) -> CargoTargets:
    """Index the workspace and the standalone TFQM test package by repository-relative source."""
    workspace = repo_root / "code/rust"
    root_manifest = workspace / "Cargo.toml"
    if not root_manifest.is_file():
        return {}
    with root_manifest.open("rb") as f:
        members = tomllib.load(f).get("workspace", {}).get("members", [])
    manifests = {root_manifest, workspace / "tests/tfqm_engine/Cargo.toml"}
    for member in members:
        manifests.update(directory / "Cargo.toml" for directory in workspace.glob(member))

    targets: dict[str, tuple[str, str]] = {}
    for manifest in sorted(manifests):
        if not manifest.is_file():
            continue
        with manifest.open("rb") as f:
            data = tomllib.load(f)
        package = data.get("package")
        if not package:
            continue
        directory = manifest.parent.relative_to(repo_root).as_posix()
        for kind, conventional_dir, auto in (
            ("test", "tests", "autotests"),
            ("bin", "src/bin", "autobins"),
        ):
            declared = {target["name"]: target.get("path") for target in data.get(kind, [])}
            for name, path in declared.items():
                if path is not None:
                    source = posixpath.normpath(f"{directory}/{path}")
                    targets[source] = (package["name"], f"{kind}:{name}")
            parent = manifest.parent / conventional_dir
            for source in (*parent.glob("*.rs"), *parent.glob("*/main.rs")):
                name = source.stem if source.parent == parent else source.parent.name
                if declared.get(name) is not None:
                    continue
                if package.get(auto, True) or name in declared:
                    key = source.relative_to(repo_root).as_posix()
                    targets.setdefault(key, (package["name"], f"{kind}:{name}"))
    return targets


def resolve_rust_crate_target(
    check_rel: str, manifest_cache: dict[str, CargoTargets], repo_root: Path
) -> tuple[str, str]:
    key = str(repo_root)
    if key not in manifest_cache:
        manifest_cache[key] = cargo_check_targets(repo_root)
    cargo_targets = manifest_cache[key]
    check_dirs = ("code/rust/checks/", "code/rust/tests/", "code/rust/cognitive_warfare/tests/", "code/rust/src/")
    if check_rel.startswith(check_dirs) and check_rel in cargo_targets:
        return cargo_targets[check_rel]
    # Historical v1 snapshots used src/checks and may lack their Cargo manifests.
    parts = check_rel.split("/")
    stem = Path(check_rel).stem
    if not cargo_targets and check_rel.startswith("code/rust/tests/lggr/"):
        return "lggr_derivations", f"test:{stem}"
    if check_rel.startswith("code/rust/src/cognitive_warfare/tests/"):
        return "inquiry-boundary", f"test:{stem}"
    if parts[:4] == ["code", "rust", "src", "checks"] and len(parts) >= 7:
        pkg = parts[4]
        if parts[5:-1] == ["src", "bin"]:
            return pkg, f"bin:{stem}"
        if parts[5:-1] == ["tests"]:
            return pkg, f"test:{stem}"
    return "workspace", f"file:{stem}"


def _file_sha256_cached(rel_path: str, repo_root: Path, cache: dict[str, str | None]) -> str | None:
    if rel_path not in cache:
        p = repo_root / rel_path
        cache[rel_path] = sha256_bytes(p.read_bytes()) if p.is_file() else None
    return cache[rel_path]


def _relocate_rust_path(recorded: str, reloc: dict[str, str]) -> str:
    actual = reloc.get(recorded, recorded)
    if actual.startswith("code/rust/checks/"):
        actual = "code/rust/src/checks/" + actual[len("code/rust/checks/") :]
    return actual


def _valid_rust_verification_receipt(
    receipt_rel: str,
    check_rel: str,
    repo_root: Path,
    file_sha_cache: dict[str, str | None],
    reloc: dict[str, str],
) -> bool:
    rr_path = repo_root / receipt_rel
    if not rr_path.is_file():
        return False
    try:
        rr = json.loads(rr_path.read_text(encoding="utf-8"))
    except Exception:
        return False
    schema = rr.get("schema")
    if not isinstance(schema, str) or not schema.endswith("_rust_verification/1"):
        return False
    tests = rr.get("tests") or {}
    if (
        rr.get("exit_status") != 0
        or tests.get("failed", 1) != 0
        or tests.get("ignored", 1) != 0
        or not tests.get("passed")
    ):
        return False
    file_hashes = rr.get("file_sha256")
    if not isinstance(file_hashes, dict) or not file_hashes:
        return False
    bound_paths: set[str] = set()
    for k, expected in file_hashes.items():
        actual_rel = _relocate_rust_path(k, reloc)
        if _file_sha256_cached(actual_rel, repo_root, file_sha_cache) != expected:
            return False
        bound_paths.add(k)
        bound_paths.add(actual_rel)
    return check_rel in bound_paths or _relocate_rust_path(check_rel, reloc) in bound_paths


def _fresh_gated_receipt_path(
    check_rel: str,
    repo_root: Path,
    file_sha_cache: dict[str, str | None],
    reloc: dict[str, str],
) -> str | None:
    stem = Path(check_rel).stem
    base_rel = "dag/derivations/integration/verification/evidence/gated_execution_receipts"
    for sub in (f"current/v2/{stem}.json", f"current/{stem}.json", f"{stem}.json"):
        rel = f"{base_rel}/{sub}"
        p = repo_root / rel
        if not p.is_file():
            continue
        try:
            rec = json.loads(p.read_text(encoding="utf-8"))
        except Exception:
            return None
        if rec.get("schema") != "omega_codex.gated_execution_receipt/2":
            return None
        if (
            rec.get("exit_code") != 0
            or rec.get("result") != "PASS"
            or rec.get("tests_run", 0) <= 0
            or rec.get("failures", 1) != 0
            or rec.get("errors", 1) != 0
            or rec.get("skipped", 1) != 0
        ):
            return None
        bound = rec.get("bound_sha256")
        if not isinstance(bound, dict) or not bound:
            return None
        bound_paths: set[str] = set()
        for path_key, expected in bound.items():
            actual_rel = _relocate_rust_path(path_key, reloc)
            if _file_sha256_cached(actual_rel, repo_root, file_sha_cache) != expected:
                return None
            bound_paths.add(path_key)
            bound_paths.add(actual_rel)
        if check_rel in bound_paths or _relocate_rust_path(check_rel, reloc) in bound_paths:
            return rel
        return None
    return None


def _external_url_locators(text: str) -> list[dict[str, Any]]:
    locs: list[dict[str, Any]] = []
    seen: set[str] = set()
    for m in URL_RE.finditer(text):
        url = m.group(0).rstrip(".,;")
        if url in seen:
            continue
        seen.add(url)
        scheme = "url"
        identifier = url
        if "zenodo.org" in url:
            scheme = "zenodo"
        elif "arxiv.org" in url:
            scheme = "arxiv"
        elif "doi.org" in url:
            scheme = "doi"
        locs.append(
            {
                "kind": "external_uri",
                "role": "correspondence_external_reference",
                "scheme": scheme,
                "uri": url,
                "identifier": identifier,
            }
        )
    return locs


def build_artifact_locators(
    node: dict[str, Any],
    lean_by_module: dict[str, dict[str, Any]],
    repo_root: Path,
    file_sha_cache: dict[str, str | None],
    manifest_cache: dict[str, CargoTargets],
    reloc: dict[str, str],
) -> tuple[list[dict[str, Any]], dict[str, Any] | None]:
    """Losslessly convert all 15 v1 artifact keys and TFQ-* metadata into ArtifactLocator[] + legacy_source_record."""
    artifacts = node.get("artifacts") or {}
    locators: list[dict[str, Any]] = []
    legacy: dict[str, Any] = {}

    # 1. Primary Lean formalization (lean_file + lean_module + lean_theorems + receipt_json)
    lean_file = artifacts.get("lean_file")
    lean_module = artifacts.get("lean_module")
    lean_theorems = artifacts.get("lean_theorems") or []
    receipt_json = artifacts.get("receipt_json")
    if lean_file and lean_module:
        inv = lean_by_module.get(lean_module, {})
        loc: dict[str, Any] = {
            "kind": "lean_decl",
            "role": "primary_lean_proof",
            "module": lean_module,
            "file": lean_file,
            "theorems": list(lean_theorems),
        }
        if receipt_json:
            loc["receipt_path"] = receipt_json
        src_sha = _file_sha256_cached(lean_file, repo_root, file_sha_cache)
        if src_sha:
            loc["source_sha256"] = src_sha
        if inv.get("allowed_axioms"):
            loc["allowed_axioms"] = list(inv["allowed_axioms"])
        locators.append(loc)

    for proof in artifacts.get("supporting_lean_proofs", []):
        module = proof["lean_module"]
        path = proof["lean_file"]
        locator = {
            "kind": "lean_decl", "role": "supporting_lean_proof", "module": module,
            "file": path, "receipt_path": proof["receipt_json"], "theorems": proof["lean_theorems"],
        }
        digest = _file_sha256_cached(path, repo_root, file_sha_cache)
        if digest:
            locator["source_sha256"] = digest
        if module in lean_by_module:
            locator["allowed_axioms"] = lean_by_module[module]["allowed_axioms"]
        locators.append(locator)

    # 2. Secondary lean_files (e.g. DER-366)
    for sec_lean in artifacts.get("lean_files") or []:
        sec_loc: dict[str, Any] = {
            "kind": "local_disk",
            "role": "secondary_lean_source",
            "path": sec_lean,
        }
        sha = _file_sha256_cached(sec_lean, repo_root, file_sha_cache)
        if sha:
            sec_loc["content_sha256"] = sha
        locators.append(sec_loc)

    # 3. Rust checks (+ rust_receipt_json or fresh gated receipt binding when present)
    rust_receipt_json = artifacts.get("rust_receipt_json")
    for rc in artifacts.get("rust_checks") or []:
        crate, target = resolve_rust_crate_target(rc, manifest_cache, repo_root)
        rc_loc: dict[str, Any] = {
            "kind": "rust_check",
            "role": "rust_check",
            "crate": crate,
            "target": target,
            "file": rc,
        }
        chosen_receipt: str | None = None
        if rust_receipt_json and _valid_rust_verification_receipt(
            rust_receipt_json, rc, repo_root, file_sha_cache, reloc
        ):
            chosen_receipt = rust_receipt_json
        else:
            chosen_receipt = _fresh_gated_receipt_path(rc, repo_root, file_sha_cache, reloc)
        if chosen_receipt:
            rc_loc["receipt_path"] = chosen_receipt
            rsha = _file_sha256_cached(chosen_receipt, repo_root, file_sha_cache)
            if rsha:
                rc_loc["bound_sha256"] = rsha
        else:
            fsha = _file_sha256_cached(rc, repo_root, file_sha_cache)
            if fsha:
                rc_loc["bound_sha256"] = fsha
        locators.append(rc_loc)

    # 4. receipt_checker_after_registration (DER-250)
    rc_after = artifacts.get("receipt_checker_after_registration")
    if rc_after:
        crate, target = resolve_rust_crate_target(rc_after, manifest_cache, repo_root)
        loc_after: dict[str, Any] = {
            "kind": "rust_check",
            "role": "post_registration_receipt_checker",
            "crate": crate,
            "target": target,
            "file": rc_after,
        }
        fresh_after = _fresh_gated_receipt_path(rc_after, repo_root, file_sha_cache, reloc)
        if fresh_after:
            loc_after["receipt_path"] = fresh_after
            rsha = _file_sha256_cached(fresh_after, repo_root, file_sha_cache)
            if rsha:
                loc_after["bound_sha256"] = rsha
        else:
            fsha = _file_sha256_cached(rc_after, repo_root, file_sha_cache)
            if fsha:
                loc_after["bound_sha256"] = fsha
        locators.append(loc_after)

    # 5. rust_receipt_json as local_disk record
    if rust_receipt_json:
        rr_loc: dict[str, Any] = {
            "kind": "local_disk",
            "role": "rust_verification_receipt",
            "path": rust_receipt_json,
        }
        sha = _file_sha256_cached(rust_receipt_json, repo_root, file_sha_cache)
        if sha:
            rr_loc["content_sha256"] = sha
        locators.append(rr_loc)

    # 6. rust_modules
    for rm in artifacts.get("rust_modules") or []:
        rm_loc: dict[str, Any] = {
            "kind": "local_disk",
            "role": "rust_implementation",
            "path": rm,
        }
        sha = _file_sha256_cached(rm, repo_root, file_sha_cache)
        if sha:
            rm_loc["content_sha256"] = sha
        locators.append(rm_loc)

    # 7. rust_adapters (DER-600)
    for ra in artifacts.get("rust_adapters") or []:
        ra_loc: dict[str, Any] = {
            "kind": "local_disk",
            "role": "rust_adapter",
            "path": ra,
        }
        sha = _file_sha256_cached(ra, repo_root, file_sha_cache)
        if sha:
            ra_loc["content_sha256"] = sha
        locators.append(ra_loc)

    # 8. rust_diagnostics (TFQ-0689)
    for rd in artifacts.get("rust_diagnostics") or []:
        m = DIAG_RE.match(rd.strip())
        if m:
            path_part, symbol_part, note_part = m.group(1), m.group(2), m.group(3)
            rd_loc: dict[str, Any] = {
                "kind": "local_disk",
                "role": "rust_diagnostic_counterexample",
                "path": path_part,
                "symbol": symbol_part,
            }
            if note_part:
                rd_loc["note"] = note_part
            sha = _file_sha256_cached(path_part, repo_root, file_sha_cache)
            if sha:
                rd_loc["content_sha256"] = sha
            locators.append(rd_loc)
        else:
            locators.append({"kind": "local_disk", "role": "rust_diagnostic_counterexample", "path": rd})

    # 9. doc_refs
    for doc_ref in artifacts.get("doc_refs") or []:
        path_part = doc_ref.split("#", 1)[0]
        dr_loc: dict[str, Any] = {
            "kind": "local_disk",
            "role": "document_reference",
            "path": path_part,
        }
        if "#" in doc_ref:
            dr_loc["symbol"] = doc_ref.split("#", 1)[1]
        sha = _file_sha256_cached(path_part, repo_root, file_sha_cache)
        if sha:
            dr_loc["content_sha256"] = sha
        locators.append(dr_loc)

    # 10. legacy_audit_scripts
    for script in artifacts.get("legacy_audit_scripts") or []:
        sc_loc: dict[str, Any] = {
            "kind": "local_disk",
            "role": "legacy_audit_script_archived",
            "path": script,
        }
        sha = _file_sha256_cached(script, repo_root, file_sha_cache)
        if sha:
            sc_loc["content_sha256"] = sha
        locators.append(sc_loc)

    # 11. agda_files (OWE-350)
    for agda in artifacts.get("agda_files") or []:
        ag_loc: dict[str, Any] = {
            "kind": "local_disk",
            "role": "agda_formalization",
            "path": agda,
        }
        sha = _file_sha256_cached(agda, repo_root, file_sha_cache)
        if sha:
            ag_loc["content_sha256"] = sha
        locators.append(ag_loc)

    # 12. rust_correspondence prose + embedded URLs
    rust_corr = artifacts.get("rust_correspondence")
    if rust_corr:
        legacy["rust_correspondence"] = rust_corr
        locators.extend(_external_url_locators(rust_corr))

    # 13. TFQ-* top-level metadata & discrepancies
    for tfq_key in ("uuid", "stage", "claim_type", "parents", "children"):
        if tfq_key in node:
            legacy[tfq_key] = node[tfq_key]
    if "lean_module" in node and node["lean_module"] != lean_module:
        legacy["top_level_lean_module"] = node["lean_module"]
    if "lean_theorems" in node and node["lean_theorems"] != lean_theorems:
        legacy["extra_lean_theorems"] = list(node["lean_theorems"])
    if "rust_module" in node and node["rust_module"]:
        pm = node["rust_module"]
        legacy["primary_rust_module"] = pm
        pm_loc: dict[str, Any] = {
            "kind": "local_disk",
            "role": "tfq_primary_rust_module",
            "path": pm,
        }
        sha = _file_sha256_cached(pm, repo_root, file_sha_cache)
        if sha:
            pm_loc["content_sha256"] = sha
        locators.append(pm_loc)

    return locators, (legacy if legacy else None)


def _node_gate_status(
    node: dict[str, Any],
    repo_root: Path,
    file_sha_cache: dict[str, str | None],
    reloc: dict[str, str],
) -> str:
    bucket = node["bucket"]
    status = node["status_detail"]
    if bucket == "IMAGINED":
        return "OWED"
    if bucket == "OWED":
        return "LEGACY_UNATTESTED" if status == "DISCHARGED_PROOF_OBLIGATION" else "OWED"
    # bucket == "DERIVED"
    if status in ("DERIVED_CONDITIONALLY", "RUST_VERIFIED"):
        return "LEGACY_UNATTESTED"
    artifacts = node.get("artifacts") or {}
    if not artifacts.get("lean_file") or not artifacts.get("receipt_json"):
        return "LEGACY_UNATTESTED"
    rust_receipt_json = artifacts.get("rust_receipt_json")
    all_rust_checks = list(artifacts.get("rust_checks") or [])
    if artifacts.get("receipt_checker_after_registration"):
        all_rust_checks.append(artifacts["receipt_checker_after_registration"])
    for rc in all_rust_checks:
        has_topic_rec = bool(
            rust_receipt_json
            and _valid_rust_verification_receipt(
                rust_receipt_json, rc, repo_root, file_sha_cache, reloc
            )
        )
        has_gated_rec = _fresh_gated_receipt_path(rc, repo_root, file_sha_cache, reloc) is not None
        if not (has_topic_rec or has_gated_rec):
            return "LEGACY_UNATTESTED"
    return "APPROVED"


def _build_taxonomy_fields(
    node: dict[str, Any],
    reviews_by_id: dict[str, dict[str, Any]],
    inherited_by_id: dict[str, dict[str, Any]],
    vocab_by_key: dict[str, dict[str, Any]],
) -> tuple[list[dict[str, Any]], str | None, dict[str, Any] | None]:
    nid = node["id"]
    stmt_sha = sha256_text(node["statement"])
    if nid in reviews_by_id:
        rev = reviews_by_id[nid]
        primary = rev.get("primary", "")
        secondary = rev.get("secondary") or []
        role = rev.get("role")
        slug = rev.get("slug")
        rev_sha = rev.get("statement_sha256", stmt_sha)
        topic_review = "statement-reviewed" if primary else "reviewed-catalogue-record"
        subjects: list[dict[str, Any]] = []
        ordered = ([primary] if primary else []) + list(secondary)
        for idx, key in enumerate(ordered):
            v = vocab_by_key[key]
            subjects.append(
                {
                    "system": v["system"],
                    "code": v["code"],
                    "key": key,
                    "label": v["label"],
                    "role": "primary" if (idx == 0 and primary) else "secondary",
                    "statement_sha256": rev_sha,
                    "review_slug": slug,
                }
            )
        tax_review: dict[str, Any] = {
            "reviewed_statement_sha256": rev_sha,
            "topic_review": topic_review,
            "slug": slug,
            "status": "CURRENT",
            "rationale": rev.get("rationale", ""),
        }
        if rev.get("matching_source"):
            tax_review["matching_source"] = rev["matching_source"]
        if rev.get("comparison"):
            tax_review["comparison"] = rev["comparison"]
        return subjects, role, tax_review

    if nid in inherited_by_id:
        inh = inherited_by_id[nid]
        src_id = inh["source_id"]
        src_rev = reviews_by_id[src_id]
        primary = src_rev.get("primary", "")
        secondary = src_rev.get("secondary") or []
        slug = src_rev.get("slug")
        rev_sha = inh.get("statement_sha256", stmt_sha)
        subjects = []
        ordered = ([primary] if primary else []) + list(secondary)
        for idx, key in enumerate(ordered):
            v = vocab_by_key[key]
            subjects.append(
                {
                    "system": v["system"],
                    "code": v["code"],
                    "key": key,
                    "label": v["label"],
                    "role": "primary" if (idx == 0 and primary) else "secondary",
                    "statement_sha256": rev_sha,
                    "review_slug": slug,
                }
            )
        tax_review = {
            "reviewed_statement_sha256": rev_sha,
            "topic_review": "identical-claim-text",
            "slug": slug,
            "status": "CURRENT",
            "matching_source": src_id,
            "rationale": f"Inherited subject classification from discharged source {src_id}.",
        }
        return subjects, "obligation-record", tax_review

    return [], STATUS_ROLES.get(node["status_detail"]), None


def migrate_v1_to_v2(
    *,
    v1_path: Path,
    taxonomy_dir: Path,
    out_dir: Path,
    repo_root: Path,
) -> dict[str, Any]:
    """Deterministically migrate v1 derivation_dag.json into sharded dag/v2/ store."""
    raw_v1 = v1_path.read_text(encoding="utf-8").replace("\r\n", "\n")
    v1_sha256 = sha256_text(raw_v1)
    v1 = json.loads(raw_v1)

    vocab_list = json.loads((taxonomy_dir / "vocabulary.json").read_text(encoding="utf-8"))
    vocab_by_key = {row["key"]: row for row in vocab_list}
    ext_dir = taxonomy_dir / "vocabulary_extensions"
    if ext_dir.is_dir():
        for ext_file in sorted(ext_dir.glob("*.json")):
            for row in json.loads(ext_file.read_text(encoding="utf-8")):
                vocab_by_key.setdefault(row["key"], row)

    reviews_by_id = {
        row["dag_id"]: row
        for row in json.loads((taxonomy_dir / "reviews.json").read_text(encoding="utf-8"))
    }
    inherited_by_id = {
        row["dag_id"]: row
        for row in json.loads((taxonomy_dir / "inherited_discharges.json").read_text(encoding="utf-8"))
    }

    reloc_path = repo_root / "dag/derivations/lean_receipt_relocations.json"
    reloc: dict[str, str] = json.loads(reloc_path.read_text(encoding="utf-8")) if reloc_path.is_file() else {}
    # Also handle code/rust/checks/ -> code/rust/src/checks/
    lean_by_module = {entry["module"]: entry for entry in v1.get("lean_inventory", [])}

    file_sha_cache: dict[str, str | None] = {}
    manifest_cache: dict[str, CargoTargets] = {}

    v1_nodes = v1["nodes"]
    v1_edges = v1["edges"]

    outgoing: dict[str, list[str]] = {n["id"]: [] for n in v1_nodes}
    incoming: dict[str, list[str]] = {n["id"]: [] for n in v1_nodes}
    v1_node_by_id = {n["id"]: n for n in v1_nodes}

    edge_records: list[dict[str, Any]] = []
    seen_edge_paths: set[str] = set()
    edge_kind_counts: dict[str, int] = {}

    for edge in v1_edges:
        src_id = edge["from"]
        dst_id = edge["to"]
        kind = edge["kind"]
        edge_id = f"EDGE::{src_id}::{kind}::{dst_id}"
        rel_edge = edge_rel_path(edge_id)
        if rel_edge in seen_edge_paths:
            raise ValueError(f"Edge filename collision detected: {rel_edge} for {edge_id}")
        seen_edge_paths.add(rel_edge)

        outgoing[src_id].append(edge_id)
        incoming[dst_id].append(edge_id)

        from_node = v1_node_by_id[src_id]
        to_node = v1_node_by_id[dst_id]
        from_defines = set(from_node.get("defines_terms") or [])
        to_holds = set(to_node.get("holds_on") or [])
        if kind == "supplies_terms":
            terms_applied = sorted(from_defines & to_holds)
        else:
            terms_applied = []

        edge_kind_counts[kind] = edge_kind_counts.get(kind, 0) + 1
        edge_rec: dict[str, Any] = {
            "schema_version": SCHEMA_VERSION,
            "edge_id": edge_id,
            "from_id": src_id,
            "to_id": dst_id,
            "kind": kind,
            "is_deductive": kind != "motivates_bridge",
            "terms_applied": terms_applied,
            "edge_terms_docs": [],
            "gate_status": "LEGACY_UNATTESTED",
            "note": edge["note"],
            "note_sha256": sha256_text(edge["note"]),
        }
        edge_records.append(edge_rec)

    node_records: list[dict[str, Any]] = []
    seen_node_paths: set[str] = set()
    node_gate_counts: dict[str, int] = {}

    for node in v1_nodes:
        nid = node["id"]
        rel_node = node_rel_path(nid)
        if rel_node in seen_node_paths:
            raise ValueError(f"Node filename collision detected: {rel_node} for {nid}")
        seen_node_paths.add(rel_node)

        locators, legacy_source_record = build_artifact_locators(
            node, lean_by_module, repo_root, file_sha_cache, manifest_cache, reloc
        )
        subjects, claim_role, taxonomy_review = _build_taxonomy_fields(
            node, reviews_by_id, inherited_by_id, vocab_by_key
        )
        gate_status = _node_gate_status(node, repo_root, file_sha_cache, reloc)
        node_gate_counts[gate_status] = node_gate_counts.get(gate_status, 0) + 1

        node_rec: dict[str, Any] = {
            "schema_version": SCHEMA_VERSION,
            "id": nid,
            "code": node["code"],
            "title": node["title"],
            "statement": node["statement"],
            "statement_sha256": sha256_text(node["statement"]),
            "bucket": node["bucket"],
            "status_detail": node["status_detail"],
            "layer": node["layer"],
            "holds_on": list(node.get("holds_on") or []),
            "defines_terms": list(node.get("defines_terms") or []),
            "subjects": subjects,
            "outgoing_edge_ids": sorted(outgoing[nid]),
            "incoming_edge_ids": sorted(incoming[nid]),
            "artifacts": locators,
            "revision": 1,
            "gate_status": gate_status,
        }
        if node.get("research_map_refs"):
            node_rec["research_map_refs"] = list(node["research_map_refs"])
        if claim_role:
            node_rec["claim_role"] = claim_role
        for opt_key in ("price_evidence", "claim_alignment", "evidence_class", "discrepancy_record", "related_results"):
            if opt_key in node and node[opt_key] is not None:
                node_rec[opt_key] = node[opt_key]
        if legacy_source_record is not None:
            node_rec["legacy_source_record"] = legacy_source_record
        if taxonomy_review is not None:
            node_rec["taxonomy_review"] = taxonomy_review

        node_records.append(node_rec)

    # Ensure core directories exist
    for sub in (
        "indexes",
        "nodes",
        "edges",
        "terms_docs",
        "proposals/pending",
        "proposals/rejected",
        "receipts/gates",
        "schemas",
    ):
        (out_dir / sub).mkdir(parents=True, exist_ok=True)

    # Write indexes
    terms_catalog = v1.get("terms_catalog", {})
    lean_inventory = v1.get("lean_inventory", [])
    source_graphs_tfqm = (v1.get("source_graphs") or {}).get("tfqm", {})
    write_canonical_json(out_dir / "indexes/terms_catalog.json", terms_catalog)
    write_canonical_json(out_dir / "indexes/lean_inventory.json", lean_inventory)
    write_canonical_json(out_dir / "indexes/source_graphs_tfqm.json", source_graphs_tfqm)

    # Write sharded nodes and edges
    max_rel_len = 0
    for node_rec in node_records:
        rel = node_rel_path(node_rec["id"])
        repo_rel = f"{out_dir.as_posix().rstrip('/')}/{rel}" if not out_dir.is_absolute() else rel
        max_rel_len = max(max_rel_len, len(repo_rel))
        write_canonical_json(out_dir / rel, node_rec)

    for edge_rec in edge_records:
        rel = edge_rel_path(edge_rec["edge_id"])
        repo_rel = f"{out_dir.as_posix().rstrip('/')}/{rel}" if not out_dir.is_absolute() else rel
        max_rel_len = max(max_rel_len, len(repo_rel))
        write_canonical_json(out_dir / rel, edge_rec)

    total_theorems = sum(int(entry.get("theorems_checked", 0)) for entry in lean_inventory)

    next_seq = 1
    existing_manifest_path = out_dir / "manifest.json"
    if existing_manifest_path.is_file():
        try:
            prev_seq = int(json.loads(existing_manifest_path.read_text(encoding="utf-8")).get("snapshot_seq", 0))
            if prev_seq >= 1:
                next_seq = prev_seq + 1
        except (OSError, ValueError, TypeError, json.JSONDecodeError):
            pass

    # Write manifest.json
    manifest = {
        "schema_version": SCHEMA_VERSION,
        "title": v1["title"],
        "description": v1["description"],
        "migrated_from_v1_sha256": v1_sha256,
        "snapshot_seq": next_seq,
        "sharding_spec": {
            "algorithm": "sha256_prefix",
            "prefix_hex_chars": 2,
            "max_stem_chars": MAX_STEM_CHARS,
            "colon_replacement": "__",
        },
        "buckets": v1["buckets"],
        "claim_hygiene_scope": v1["claim_hygiene_scope"],
        "review_checkpoints": v1.get("review_checkpoints", []),
        "subject_systems_ref": "dag/taxonomy/subject_systems.json",
        "vocabulary_extensions_dir": "dag/taxonomy/vocabulary_extensions",
        "source_graphs_ref": "indexes/source_graphs_tfqm.json",
        "terms_catalog_ref": "indexes/terms_catalog.json",
        "lean_inventory_ref": "indexes/lean_inventory.json",
        "counts": {
            "nodes": len(node_records),
            "edges": len(edge_records),
            "terms_docs": 0,
            "terms_catalog": len(terms_catalog),
            "lean_modules": len(lean_inventory),
            "lean_theorems": total_theorems,
        },
    }
    write_canonical_json(out_dir / "manifest.json", manifest)

    def _rel_posix(p: Path) -> str:
        try:
            return p.resolve().relative_to(repo_root.resolve()).as_posix()
        except ValueError:
            return p.as_posix()

    receipt_payload = {
        "schema_version": "omega_codex.dag_v2_migration_receipt/1",
        "status": "PASS",
        "source_v1_path": _rel_posix(v1_path),
        "source_v1_sha256": v1_sha256,
        "target_v2_root": _rel_posix(out_dir),
        "manifest_sha256": sha256_bytes((out_dir / "manifest.json").read_bytes()),
        "counts": {
            "nodes": len(node_records),
            "edges": len(edge_records),
            "terms_catalog": len(terms_catalog),
            "lean_modules": len(lean_inventory),
            "lean_theorems": total_theorems,
            "legacy_unattested_edges": len(edge_records),
            "node_gate_status": dict(sorted(node_gate_counts.items())),
            "edge_kinds": dict(sorted(edge_kind_counts.items())),
            "max_shard_path_chars": max_rel_len,
        },
    }
    receipt_path = out_dir / "receipts/migration_v1_to_v2_receipt.json"
    write_canonical_json(receipt_path, receipt_payload)
    return receipt_payload


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--v1-path", default="dag/derivation_dag.json")
    parser.add_argument("--taxonomy-dir", default="dag/taxonomy")
    parser.add_argument("--out-dir", default="dag/v2")
    parser.add_argument("--repo-root", default=".")
    args = parser.parse_args()

    repo_root = Path(args.repo_root).resolve()
    v1_path = (repo_root / args.v1_path) if not Path(args.v1_path).is_absolute() else Path(args.v1_path)
    taxonomy_dir = (repo_root / args.taxonomy_dir) if not Path(args.taxonomy_dir).is_absolute() else Path(args.taxonomy_dir)
    out_dir = (repo_root / args.out_dir) if not Path(args.out_dir).is_absolute() else Path(args.out_dir)

    receipt = migrate_v1_to_v2(
        v1_path=v1_path,
        taxonomy_dir=taxonomy_dir,
        out_dir=out_dir,
        repo_root=repo_root,
    )
    print(json.dumps(receipt, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
