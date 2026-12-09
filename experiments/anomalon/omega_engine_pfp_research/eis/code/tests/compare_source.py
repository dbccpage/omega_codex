"""Compare finite outcomes with exact pinned source bytes; never edit the source repo."""
from __future__ import annotations

import argparse
from dataclasses import asdict
import hashlib
import importlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from pfp_eis.clonal_selection import ClonalCandidate, check_kill_condition
from pfp_eis.self_panel import SelfPanel

PIN = "23af7a1bce7c45ff40931be7a227fbcfcce420d7"


def compare(source_repo: Path) -> dict:
    crosswalk = json.loads((Path(__file__).resolve().parents[2] /
                            "docs/source_crosswalk.json").read_text(encoding="utf-8"))
    bindings = []
    with tempfile.TemporaryDirectory(prefix="eis-pinned-source-") as scratch:
        package = Path(scratch) / "legacy_eis"
        package.mkdir()
        (package / "__init__.py").write_bytes(b"")
        source_matches = None
        for artifact in crosswalk["source_artifacts"]:
            raw = subprocess.check_output([
                "git", "-C", str(source_repo), "show", PIN + ":" + artifact["path"],
            ])
            blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
            if blob != artifact["git_blob_oid"] or hashlib.sha256(raw).hexdigest() != artifact["sha256"]:
                raise RuntimeError("SOURCE_BINDING_MISMATCH: " + artifact["path"])
            if artifact["path"] == "atlas/atlas_claim_matches.json":
                source_matches = json.loads(raw)
            bindings.append({"path": artifact["path"], "git_blob_oid": blob, "sha256": artifact["sha256"]})
            if artifact["path"] in ("pfp/domain/immune/clonal_selection.py", "pfp/domain/immune/thymus.py"):
                (package / Path(artifact["path"]).name).write_bytes(raw)
        claim = next(row for row in source_matches["results"] if row["atlas_id"] == "ATL-P006-009")
        actual_relations = {(node, claim["atlas_id"], claim["relation"]) for node in claim["nodes"]}
        partial = claim["partial_evidence"]
        actual_relations.update((node, claim["atlas_id"], partial["relation"]) for node in partial["nodes"])
        expected_relations = {(r["from"], r["to"], r["relation"]) for r in crosswalk["evidence_relations"]}
        if actual_relations != expected_relations:
            raise RuntimeError("SOURCE_EVIDENCE_RELATION_MISMATCH")
        sys.path.insert(0, scratch)
        try:
            legacy = importlib.import_module("legacy_eis.clonal_selection")
            legacy_panel = importlib.import_module("legacy_eis.thymus").SelfPanel
            rows = []
            for name, pattern, strings in (
                ("invalid_regex", "broken([", ["clean"]),
                ("benign_match", r"duality\s+gap", ["clean", "exact duality gap is zero"]),
                ("clean_nonmatch", "absent", ["clean"]),
                ("first_case_insensitive_match", "duality", ["DUALITY", "duality"]),
            ):
                parent = ClonalCandidate("parent", "external", "outside")
                clone = ClonalCandidate("clone", "external", pattern, "parent")
                old_parent = legacy.ClonalCandidate("parent", "external", "outside")
                old_clone = legacy.ClonalCandidate("clone", "external", pattern, parent_id="parent")
                old_before = asdict(old_parent), asdict(old_clone)
                old = legacy.ClonalSelectionEngine.check_kill_condition(
                    old_clone, old_parent, legacy_panel.from_strings(strings))
                new = check_kill_condition(clone, parent, SelfPanel.from_strings(strings))
                if old[0] != new[0] or (old[1] is None) != (new[1] is None):
                    raise RuntimeError("OUTCOME_MISMATCH: " + name)
                fields = ("clone_id", "parent_id", "violating_sample_id", "violating_sample_digest",
                          "status", "authority_effect") if old[0] else ("code", "clone_id", "parent_id")
                if old[1] is not None:
                    for field in fields:
                        if getattr(old[1], field) != getattr(new[1], field):
                            raise RuntimeError("FIELD_MISMATCH: " + name + ":" + field)
                if (asdict(old_parent), asdict(old_clone)) != old_before:
                    raise RuntimeError("SOURCE_CANDIDATE_MUTATED")
                rows.append({"case": name, "matched": True, "killed": new[0],
                             "record_kind": type(new[1]).__name__ if new[1] is not None else None})
        finally:
            sys.path.remove(scratch)
            for name in ("legacy_eis.clonal_selection", "legacy_eis.thymus", "legacy_eis"):
                sys.modules.pop(name, None)
    return {"source_revision": PIN, "source_bindings": bindings, "cases": rows,
            "scope": "finite Python projected fields only; target hashes differ; no Rust replay",
            "authority_effect": "None", "genesis_effect": "None"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--source-repo", required=True, type=Path)
    args = parser.parse_args()
    print(json.dumps(compare(args.source_repo), sort_keys=True, indent=2))
