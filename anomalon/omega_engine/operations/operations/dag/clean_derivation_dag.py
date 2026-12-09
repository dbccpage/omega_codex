"""Audit and clean relocated artifact/receipt paths in dag/derivation_dag.json.

Preserves all claim IDs, edge topology, terms, and node statement text
(so dag/taxonomy/reviews.json statement SHA-256 digests stay intact).
Updates moved repository paths (atlas/documentation, ANA-003..006 papers,
fm/lean AnomalonCosmos moves, and code/rust moves) and records any
new Lean path relocations in dag/derivations/lean_receipt_relocations.json.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from collections import Counter
from pathlib import Path, PurePosixPath
from typing import Any


ROOT = Path(__file__).resolve().parents[5]
DEFAULT_DAG = ROOT / "dag/derivation_dag.json"
DEFAULT_RELOC = ROOT / "dag/derivations/lean_receipt_relocations.json"
DEFAULT_REPORT = ROOT / "dag/documentation/dag_clean_audit.json"

PATH_LIST_KEYS = (
    "doc_refs",
    "lean_files",
    "rust_checks",
    "rust_modules",
    "rust_adapters",
    "rust_diagnostics",
    "legacy_audit_scripts",
    "agda_files",
)
PATH_SCALAR_KEYS = (
    "lean_file",
    "receipt_json",
    "rust_receipt_json",
    "receipt_checker_after_registration",
)
SKIP_DIRS = frozenset({".git", ".lake", "target", "node_modules", "__pycache__", ".venv"})


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _dedupe_preserve(items: list[str]) -> list[str]:
    seen: set[str] = set()
    out: list[str] = []
    for item in items:
        if item not in seen:
            seen.add(item)
            out.append(item)
    return out


def _scan_repo_indexes(repo_root: Path) -> dict[str, Any]:
    """Index current files under atlas/documentation, atlas/papers, fm/lean, code/rust."""
    atlas_docs: set[str] = set()
    atlas_doc_dir = repo_root / "atlas/documentation"
    if atlas_doc_dir.is_dir():
        for entry in atlas_doc_dir.iterdir():
            if entry.is_file():
                atlas_docs.add(entry.name)

    papers_by_suffix: dict[str, list[str]] = {}
    papers_by_name: dict[str, list[str]] = {}
    papers_dir = repo_root / "atlas/papers/000_anomalon_cosmos"
    if papers_dir.is_dir():
        for cur, dirnames, filenames in os.walk(papers_dir):
            dirnames[:] = [d for d in dirnames if d not in SKIP_DIRS]
            cur_p = Path(cur)
            for fn in filenames:
                rel = (cur_p / fn).relative_to(repo_root).as_posix()
                papers_by_name.setdefault(fn, []).append(rel)
                # Strip ANA-XXX-YYY/NNN_ or ANA-XXX-YYY/ prefix for numbered dirs
                parts = PurePosixPath(rel).parts
                if len(parts) >= 5:
                    # Drop atlas/papers/000_anomalon_cosmos/ANA-.../
                    tail = "/".join(parts[4:])
                    papers_by_suffix.setdefault(tail, []).append(rel)
                    # Also strip optional leading digits like 239_
                    if "_" in parts[4] and parts[4].split("_", 1)[0].isdigit():
                        stripped = parts[4].split("_", 1)[1]
                        alt_tail = "/".join((stripped, *parts[5:]))
                        papers_by_suffix.setdefault(alt_tail, []).append(rel)

    lean_by_name: dict[str, list[str]] = {}
    lean_dir = repo_root / "fm/lean"
    if lean_dir.is_dir():
        for cur, dirnames, filenames in os.walk(lean_dir):
            dirnames[:] = [d for d in dirnames if d not in SKIP_DIRS]
            cur_p = Path(cur)
            for fn in filenames:
                if fn.endswith(".lean"):
                    rel = (cur_p / fn).relative_to(repo_root).as_posix()
                    lean_by_name.setdefault(fn, []).append(rel)

    rust_by_name: dict[str, list[str]] = {}
    rust_dir = repo_root / "code/rust"
    if rust_dir.is_dir():
        for cur, dirnames, filenames in os.walk(rust_dir):
            dirnames[:] = [d for d in dirnames if d not in SKIP_DIRS]
            cur_p = Path(cur)
            for fn in filenames:
                if fn.endswith(".rs"):
                    rel = (cur_p / fn).relative_to(repo_root).as_posix()
                    rust_by_name.setdefault(fn, []).append(rel)

    return {
        "atlas_docs": atlas_docs,
        "papers_by_suffix": papers_by_suffix,
        "papers_by_name": papers_by_name,
        "lean_by_name": lean_by_name,
        "rust_by_name": rust_by_name,
    }


def _pick_lean_candidate(
    old_path: str,
    cands: list[str],
    repo_root: Path,
    *,
    expected_sha256: str | None = None,
    theorems: list[str] | None = None,
    sha_cache: dict[str, str],
) -> str | None:
    if not cands:
        return None
    if len(cands) == 1:
        return cands[0]

    # 1. Exact receipt source_sha256 match wins unconditionally.
    if expected_sha256:
        for cand in cands:
            if cand not in sha_cache:
                sha_cache[cand] = _sha256_file(repo_root / cand)
            if sha_cache[cand] == expected_sha256:
                return cand

    # 2. If node lists theorems, filter to candidates containing at least one non-trivial theorem token
    #    (avoids 1-line stub re-exports such as `import LocalCompatibility`).
    filtered = list(cands)
    if theorems:
        matched: list[str] = []
        for cand in filtered:
            cand_path = repo_root / cand
            if cand_path.stat().st_size < 120:
                continue
            txt = cand_path.read_text(encoding="utf-8", errors="ignore")
            short_thms = [t.split(".")[-1] for t in theorems if isinstance(t, str) and t]
            if any(tok in txt for tok in short_thms[:4]):
                matched.append(cand)
        if len(matched) == 1:
            return matched[0]
        if matched:
            filtered = matched

    # 3. Prefer active canonical homes over Archive/loose_files/Imported.
    active = [
        c
        for c in filtered
        if not c.startswith(("fm/lean/Archive/", "fm/lean/AnomalonCosmos/loose_files/"))
        and "/Imported/" not in c
    ]
    if len(active) == 1:
        return active[0]
    pool = active if active else filtered

    # 4. Suffix match from the old module path.
    old_clean = old_path
    for pref in (
        "fm/lean/Archive/RecoveredSources/ExternalSources/Anomalon/Lean4/ResearchPrograms/",
        "fm/lean/Archive/RecoveredSources/ExternalSources/Anomalon/Lean4/QuantumMechanics/",
        "fm/lean/Archive/RecoveredSources/ExternalSources/Anomalon/Lean4/",
        "fm/lean/Archive/RecoveredSources/Anomalon/",
        "fm/lean/Archive/RecoveredSources/",
        "fm/lean/Studies/",
        "fm/lean/ProofChecks/",
        "fm/lean/",
        "lean4/",
    ):
        if old_clean.startswith(pref):
            old_clean = old_clean[len(pref) :]
            break
    suffix_hits = [c for c in pool if c.endswith("/" + old_clean)]
    if len(suffix_hits) == 1:
        return suffix_hits[0]

    # Prefer real files over 1-line stub re-exports
    non_stub = [c for c in pool if (repo_root / c).stat().st_size >= 120]
    if len(non_stub) == 1:
        return non_stub[0]
    if non_stub:
        pool = non_stub

    # Deterministic tie-breaker: prefer AnomalonCosmos over loose_files/Archive, Math, Sciences.
    for tier in (
        "fm/lean/AnomalonCosmos/",
        "fm/lean/Sciences/",
        "fm/lean/Math/",
        "fm/lean/ProofChecks/",
        "fm/lean/Derivations/",
    ):
        tier_hits = [
            c for c in pool if c.startswith(tier) and "loose_files/" not in c and "/Imported/" not in c
        ]
        if len(tier_hits) == 1:
            return tier_hits[0]
    return None


def _receipt_expected_sha(receipt_path: str | None, repo_root: Path, rec_cache: dict[str, str | None]) -> str | None:
    if not receipt_path:
        return None
    if receipt_path not in rec_cache:
        p = repo_root / receipt_path
        if p.is_file():
            try:
                data = json.loads(p.read_text(encoding="utf-8"))
                rec_cache[receipt_path] = data.get("source_sha256")
            except Exception:
                rec_cache[receipt_path] = None
        else:
            rec_cache[receipt_path] = None
    return rec_cache[receipt_path]


def resolve_path(
    raw_item: str,
    *,
    repo_root: Path,
    indexes: dict[str, Any],
    reloc: dict[str, str],
    expected_lean_sha: str | None = None,
    theorems: list[str] | None = None,
    sha_cache: dict[str, str],
) -> tuple[str, str | None]:
    """Resolve a path or path#fragment to its current repository path when unambiguous.

    Returns (updated_item, reason_tag_or_None).
    """
    if not isinstance(raw_item, str) or not raw_item.strip():
        return raw_item, None
    if raw_item.startswith(("http://", "https://", "cargo ", "lake ", "py ", "python ")):
        return raw_item, None

    if "#" in raw_item:
        path_part, frag = raw_item.split("#", 1)
        frag_suffix = "#" + frag
    else:
        path_part, frag_suffix = raw_item, ""

    if not ("/" in path_part or path_part.endswith((".md", ".lean", ".rs", ".json", ".py", ".tsv", ".yaml"))):
        return raw_item, None

    # Already exists on disk
    if (repo_root / path_part).is_file():
        return raw_item, None

    # Follow existing relocation map if destination exists (skipping 1-line stub re-exports when a better match exists)
    if path_part in reloc and (repo_root / reloc[path_part]).is_file():
        cand = reloc[path_part]
        cand_path = repo_root / cand
        is_tiny_lean_stub = cand.endswith(".lean") and cand_path.stat().st_size < 120
        if not is_tiny_lean_stub or (expected_lean_sha and _sha256_file(cand_path) == expected_lean_sha):
            return cand + frag_suffix, "reloc_map"

    # Rule 1: top-level atlas/<file> -> atlas/documentation/<file>
    if path_part.startswith("atlas/") and path_part.count("/") == 1:
        fname = path_part.split("/", 1)[1]
        if fname in indexes["atlas_docs"] and (repo_root / "atlas/documentation" / fname).is_file():
            return f"atlas/documentation/{fname}{frag_suffix}", "atlas_documentation"

    # Rule 2: education/004_u1_genesis/ -> atlas/papers/000_anomalon_cosmos/ANA-003-GEN/education/
    if path_part.startswith("education/004_u1_genesis/"):
        cand = "atlas/papers/000_anomalon_cosmos/ANA-003-GEN/education/" + path_part.removeprefix(
            "education/004_u1_genesis/"
        )
        if (repo_root / cand).is_file():
            return cand + frag_suffix, "education_u1_genesis"

    # Rule 3: Moved atlas/papers/ sub-programmes into 000_anomalon_cosmos
    paper_prefixes = (
        ("atlas/papers/001_witnessed_difference_programme/", "atlas/papers/000_anomalon_cosmos/ANA-004-WDP/"),
        ("atlas/papers/005_local_green_global_red_lggr/", "atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/"),
        ("atlas/papers/004_cognitive_warfare_and_limits_of_knowing/", "atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS/"),
    )
    for old_pref, new_pref in paper_prefixes:
        if path_part.startswith(old_pref):
            rest = path_part[len(old_pref) :]
            direct = new_pref + rest
            if (repo_root / direct).is_file():
                return direct + frag_suffix, "atlas_papers_cosmos"
            suffix_cands = [
                c for c in indexes["papers_by_suffix"].get(rest, []) if c.startswith(new_pref)
            ]
            if len(suffix_cands) == 1:
                return suffix_cands[0] + frag_suffix, "atlas_papers_cosmos_suffix"

    # Rule 4: Missing Lean path -> search under fm/lean/
    if path_part.startswith(("fm/lean/", "lean4/")):
        fname = PurePosixPath(path_part).name
        cands = indexes["lean_by_name"].get(fname, [])
        picked = _pick_lean_candidate(
            path_part,
            cands,
            repo_root,
            expected_sha256=expected_lean_sha,
            theorems=theorems,
            sha_cache=sha_cache,
        )
        if picked is not None:
            return picked + frag_suffix, "lean_relocated"

    # Rule 5: Missing Rust path -> search under code/rust/
    if path_part.startswith("code/rust/") and path_part.endswith(".rs"):
        fname = PurePosixPath(path_part).name
        cands = indexes["rust_by_name"].get(fname, [])
        if len(cands) == 1:
            return cands[0] + frag_suffix, "rust_unique"
        if "mub/" in path_part:
            mub_cands = [c for c in cands if c.startswith("code/rust/math/mub/")]
            if len(mub_cands) == 1:
                return mub_cands[0] + frag_suffix, "rust_mub"

    return raw_item, None


def clean_dag_data(
    v1: dict[str, Any],
    *,
    repo_root: Path,
    reloc: dict[str, str],
) -> tuple[dict[str, Any], dict[str, str], dict[str, Any]]:
    """Return (cleaned_dag, updated_reloc, audit_report) without mutating node statements."""
    indexes = _scan_repo_indexes(repo_root)
    sha_cache: dict[str, str] = {}
    rec_cache: dict[str, str | None] = {}
    updated_reloc = dict(reloc)
    changes = Counter()
    deduped_lists = 0
    still_missing: list[dict[str, str]] = []

    cleaned = json.loads(json.dumps(v1))  # deep copy preserving key structure

    # 1. Clean nodes[*].artifacts
    for node in cleaned["nodes"]:
        nid = node["id"]
        arts = node.get("artifacts")
        if not isinstance(arts, dict):
            continue
        theorems = list(arts.get("lean_theorems") or node.get("lean_theorems") or [])
        rec_path = arts.get("receipt_json")
        # Resolve receipt_json first if needed
        if isinstance(rec_path, str) and rec_path:
            new_rec, reason = resolve_path(
                rec_path, repo_root=repo_root, indexes=indexes, reloc=updated_reloc, sha_cache=sha_cache
            )
            if reason:
                arts["receipt_json"] = new_rec
                rec_path = new_rec
                changes[f"node.receipt_json:{reason}"] += 1
        expected_sha = _receipt_expected_sha(rec_path, repo_root, rec_cache)

        for key in PATH_SCALAR_KEYS:
            if key == "receipt_json":
                continue
            val = arts.get(key)
            if isinstance(val, str) and val:
                new_val, reason = resolve_path(
                    val,
                    repo_root=repo_root,
                    indexes=indexes,
                    reloc=updated_reloc,
                    expected_lean_sha=expected_sha if key == "lean_file" else None,
                    theorems=theorems if key == "lean_file" else None,
                    sha_cache=sha_cache,
                )
                if reason:
                    arts[key] = new_val
                    changes[f"node.{key}:{reason}"] += 1
                    if key == "lean_file" and val != new_val:
                        updated_reloc.setdefault(val, new_val)

        for key in PATH_LIST_KEYS:
            vals = arts.get(key)
            if not isinstance(vals, list):
                continue
            new_vals: list[str] = []
            for item in vals:
                if isinstance(item, str):
                    new_item, reason = resolve_path(
                        item,
                        repo_root=repo_root,
                        indexes=indexes,
                        reloc=updated_reloc,
                        expected_lean_sha=expected_sha if key == "lean_files" else None,
                        theorems=theorems if key == "lean_files" else None,
                        sha_cache=sha_cache,
                    )
                    if reason:
                        changes[f"node.{key}:{reason}"] += 1
                        if key == "lean_files" and item != new_item:
                            updated_reloc.setdefault(item.split("#")[0], new_item.split("#")[0])
                    new_vals.append(new_item)
            deduped = _dedupe_preserve(new_vals)
            if len(deduped) != len(new_vals):
                deduped_lists += 1
            arts[key] = deduped

        # Audit remaining missing paths on node
        for key in (*PATH_SCALAR_KEYS, *PATH_LIST_KEYS):
            raw = arts.get(key)
            items = [raw] if isinstance(raw, str) else (raw if isinstance(raw, list) else [])
            for item in items:
                if not isinstance(item, str) or item.startswith(("http://", "https://")):
                    continue
                p = item.split("#")[0]
                if p and not (repo_root / p).is_file():
                    still_missing.append({"scope": f"node:{nid}:{key}", "path": p})

    # 2. Clean lean_inventory[*].source
    for entry in cleaned.get("lean_inventory", []):
        src = entry.get("source")
        if not isinstance(src, str) or not src:
            continue
        expected_sha = _receipt_expected_sha(entry.get("receipt"), repo_root, rec_cache)
        theorems = list(entry.get("theorems") or [])
        new_src, reason = resolve_path(
            src,
            repo_root=repo_root,
            indexes=indexes,
            reloc=updated_reloc,
            expected_lean_sha=expected_sha,
            theorems=theorems,
            sha_cache=sha_cache,
        )
        if reason:
            entry["source"] = new_src
            changes[f"lean_inventory.source:{reason}"] += 1
            if src != new_src:
                updated_reloc.setdefault(src, new_src)
        if not (repo_root / entry["source"]).is_file():
            still_missing.append({"scope": f"lean_inventory:{entry.get('module','')}", "path": entry["source"]})

    # Check graph invariants
    node_ids = [n["id"] for n in cleaned["nodes"]]
    edge_triples = [(e["from"], e["kind"], e["to"]) for e in cleaned["edges"]]
    report = {
        "nodes": len(cleaned["nodes"]),
        "unique_node_ids": len(set(node_ids)),
        "edges": len(cleaned["edges"]),
        "unique_edge_triples": len(set(edge_triples)),
        "lean_inventory_count": len(cleaned.get("lean_inventory", [])),
        "changes_by_kind": dict(sorted(changes.items())),
        "total_path_updates": sum(changes.values()),
        "deduped_artifact_lists": deduped_lists,
        "remaining_missing_count": len(still_missing),
        "remaining_missing_sample": still_missing[:50],
    }
    return cleaned, updated_reloc, report


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dag", type=Path, default=DEFAULT_DAG)
    parser.add_argument("--reloc", type=Path, default=DEFAULT_RELOC)
    parser.add_argument("--report", type=Path, default=DEFAULT_REPORT)
    parser.add_argument("--apply", action="store_true", help="Write cleaned DAG, relocations, and report")
    args = parser.parse_args()

    v1 = json.loads(args.dag.read_text(encoding="utf-8"))
    reloc = json.loads(args.reloc.read_text(encoding="utf-8")) if args.reloc.is_file() else {}
    cleaned, updated_reloc, report = clean_dag_data(v1, repo_root=ROOT, reloc=reloc)

    if args.apply:
        args.dag.write_text(
            json.dumps(cleaned, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        args.reloc.write_text(
            json.dumps(dict(sorted(updated_reloc.items())), ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(
            json.dumps(report, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
