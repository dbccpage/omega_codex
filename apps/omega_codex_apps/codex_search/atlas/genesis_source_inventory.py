"""Stream revision-bound Genesis document locators for search import."""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
from collections import Counter, defaultdict
from pathlib import Path, PurePosixPath
import sys

if __package__ in {"", None}:
    sys.path.insert(0, str(Path(__file__).resolve().parents[4]))

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import Err
from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.git_adapter import SubprocessGitRepository
from anomalon.omega_engine.operations.operations.dag.derivation_layout import MANIFEST, ROOT, TYPES, verify_revision

ATLAS = "atlas/papers/000_genesis/"
DERIVATION_ROOTS = (
    "dag/derivations/01_pregenesis/",
    "dag/derivations/02_genesis/",
    "dag/derivations/05_mssn_sn/",
)
EDUCATION_ROOTS = (
    "education/000_u0_eschaton/",
    "education/001_pregenesis/",
    "education/002_sn/",
    "education/003_mssn/",
    "education/004_u1_genesis/",
    "atlas/papers/000_anomalon_cosmos/ANA-003-GEN/education/",
)
ROOTS = (ATLAS, *DERIVATION_ROOTS, *EDUCATION_ROOTS)
LINKED_SOURCES = frozenset({
    "dag/derivations/README.md",
    "dag/derivations/06_wdp/tfq_0520_sn_postnikov_refusal.md",
    "dag/derivations/integration/tfqm/stage_05_records.md",
    "dag/derivations/owe_05_occurrence_license/whole_pair.md",
    "fm/lean/U1/PartnerWalkObservation.lean",
})
DERIVATION_ARCHIVES = (
    "dag/derivations/01_pregenesis/der_19/evidence/minimal_chain/",
    "dag/derivations/01_pregenesis/der_20_seed_audit/seed_audit_2026-11-01/",
)
TEXT_SUFFIXES = {".md", ".txt", ".lean", ".py", ".rs", ".ebnf", ".sql"}
FIELDS = ("revision", "path", "git_blob", "byte_sha256", "bytes", "lines",
          "source_role", "derivation_folder_role", "file_type", "native_claim_ids")


def _value(result):
    if isinstance(result, Err):
        raise ValueError(result.error.message)
    return result.value


def _owners(dag: dict, blobs) -> dict[str, set[str]]:
    owners = defaultdict(set)
    for node in dag["nodes"]:
        artifacts = node.get("artifacts") or {}
        for key in ("doc_refs", "lean_file", "lean_files", "receipt_json", "rust_checks",
                    "legacy_audit_scripts"):
            paths = artifacts.get(key) or []
            for path in [paths] if isinstance(paths, str) else paths:
                if key == "doc_refs" and path not in blobs:
                    path = path.partition("#")[0]
                owners[path].add(node["id"])
    return owners


def _role(path: str) -> str:
    if path.startswith("fm/lean/"):
        return "formal_source"
    if path.startswith("education/"):
        if "/primitives/archive/" in path:
            return "teaching_archive"
        return "teaching_source"
    if path.startswith(ATLAS):
        if path.startswith(ATLAS + "000_u0_eschaton/reviews/"):
            return "archived_review"
        return "atlas_source"
    if path.startswith(DERIVATION_ARCHIVES):
        return "archived_derivation_source"
    if path.startswith(DERIVATION_ROOTS) and PurePosixPath(path).name.startswith("tfq_"):
        return "tfqm_stage_record"
    return "derivation_evidence"


def inventory(repository: SubprocessGitRepository, revision: str, repo_root: Path = ROOT):
    """Yield one row per tracked regular source with its exact Git identity."""
    commit = _value(repository.resolve_commit(revision))
    with repository.open_snapshot_blobs(commit, regular_only=True) as snapshot:
        blobs, read = _value(snapshot)
        folders = verify_revision(repo_root, commit)["folders"] if MANIFEST in blobs else {}
        owners = _owners(json.loads(read("dag/derivation_dag.json")), blobs)
        paths = sorted(path for path in blobs if path.startswith(ROOTS) or path in LINKED_SOURCES)
        for path in paths:
            source_path = PurePosixPath(path)
            suffix = source_path.suffix.lower()
            if suffix not in TEXT_SUFFIXES:
                continue
            raw = read(path)
            source = raw.decode("utf-8-sig")
            if not source.strip():
                continue
            parts = source_path.parts
            folder = folders.get(parts[2], {}) if parts[:2] == ("dag", "derivations") else {}
            yield {
                "revision": commit,
                "path": path,
                "git_blob": blobs[path].decode("ascii"),
                "byte_sha256": hashlib.sha256(raw).hexdigest(),
                "bytes": len(raw),
                "lines": len(source.splitlines()),
                "source_role": _role(path),
                "derivation_folder_role": folder.get("role", ""),
                "file_type": TYPES[suffix],
                "native_claim_ids": ",".join(sorted(owners.get(path, ()))),
            }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--tsv", action="store_true", help="stream source locators to stdout")
    args = parser.parse_args()
    rows = inventory(SubprocessGitRepository(Path(__file__).resolve().parents[4]), args.revision)
    if args.tsv:
        sys.stdout.reconfigure(encoding="utf-8", newline="")
        output = csv.DictWriter(sys.stdout, fieldnames=FIELDS, delimiter="\t", lineterminator="\n")
        output.writeheader()
        output.writerows(rows)
        return 0
    counts = Counter()
    digests = set()
    revision = None
    for row in rows:
        counts[row["source_role"]] += 1
        digests.add(row["byte_sha256"])
        revision = row["revision"]
    print(json.dumps({"revision": revision, "paths": sum(counts.values()),
                      "unique_source_bytes": len(digests), "roles": dict(counts)}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
