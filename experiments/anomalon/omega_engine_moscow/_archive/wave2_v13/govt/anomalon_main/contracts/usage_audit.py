"""Dependency census for active YAML declarations; not behavioral certification.

Source bindings, explicit code/test/document references, protocol declarations
and their transitive contract dependencies are retained. Unbound mathematical
declarations and superseded declarations may be removed only outside that
closure. Historical receipts and census fixtures are evidence, not callers.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
from collections import defaultdict
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
CORPORA = (
    "omega_engine_governance/contracts",
    "omega_engine_governance/contracts/contract_canonical_definitions",
)
ID = re.compile(r"(?:urn|rust):[A-Za-z0-9_:./-]+|os:[a-zA-Z_]+|LONG_HORIZON_CONTRACT_V1")
FILE = re.compile(r"(?<![A-Za-z0-9_.-])[A-Za-z0-9_.-]{1,128}\.ya?ml(?![A-Za-z0-9_.-])")
IMAGE = re.compile(r"\b[A-Z][A-Za-z0-9_]*Contract[0-9]*\b")
HISTORICAL = ("/receipts/", "/source_specs/", "/fixtures/", "/archive/", "/archives/",
              "/evidence/", "/source_snapshot/", "/frozen_sources/", "native_build_receipt",
              "_verification.json", "/contract_projections/", "MIRROR_MANIFEST.json",
              "corpus_divergence_baseline", "test_contract_corpus_divergence.py",
              "/documentation/rust_migration/", "/docs/history_recovery/",
              "/docs/recreated_run/", "/docs/native_mub_recreated_run/")


def external_references(root: Path, documents: dict[str, dict]) -> dict[str, list[str]]:
    ids, names, images = defaultdict(set), defaultdict(set), defaultdict(set)
    for path, doc in documents.items():
        if doc.get("contract_id"):
            identifier = str(doc["contract_id"])
            ids[identifier].add(path)
            # Conservative reference recognition for build.rs image_type_name.
            # A generated marker is a real code dependency, not an implementation.
            if doc.get("schema_version") == "omega.contract.v1":
                stem = identifier.rsplit(":", 2)[-2] if ":" in identifier else identifier
                image = "".join(word[:1].upper() + word[1:] for word in re.split(r"[^A-Za-z0-9]+", stem)) + "Contract"
                images[image].add(path)
        names[Path(path).name].add(path)
    tracked = subprocess.run(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"],
                             cwd=root, check=True, capture_output=True).stdout.decode().split("\0")
    references = defaultdict(set)
    for path in set(tracked):
        if (not path or path in documents or any(path.startswith(p + "/") for p in CORPORA)
                or any(part in path for part in HISTORICAL)
                or Path(path).suffix not in {".rs", ".py", ".yaml", ".yml", ".md", ".json", ".jsonl", ".toml"}):
            continue
        source = root / path
        if not source.is_file():
            continue
        text = source.read_text(encoding="utf-8", errors="replace")
        targets = set()
        for token in ID.findall(text):
            targets.update(ids.get(token, ()))
        for name in FILE.findall(text):
            targets.update(names.get(name, ()))
        for name in IMAGE.findall(text):
            targets.update(images.get(name.rstrip("0123456789"), ()))
        for target in targets:
            references[target].add(path)
    return {k: sorted(v) for k, v in references.items()}


def census(root: Path = ROOT) -> dict:
    documents, raw = {}, {}
    for corpus in CORPORA:
        for source in sorted((root / corpus).rglob("*.yaml")):
            path = source.relative_to(root).as_posix()
            raw[path] = source.read_bytes()
            doc = yaml.safe_load(raw[path])
            if not isinstance(doc, dict):
                raise ValueError(f"CONTRACT_MAPPING_REQUIRED: {path}")
            documents[path] = doc
    ids, names, aliases = defaultdict(set), defaultdict(set), defaultdict(set)
    for path, doc in documents.items():
        if doc.get("contract_id"):
            ids[str(doc["contract_id"])].add(path)
        names[Path(path).name].add(path)
        for key in ("title", "name", "role"):
            if type(doc.get(key)) is str:
                aliases[re.sub(r"[^a-z0-9]", "", doc[key].lower())].add(path)
    references = external_references(root, documents)
    retained, reason, dependencies = set(), {}, {}
    for path, doc in documents.items():
        protected = any(part in path for part in ("/base/", "/contracts_base/", "/contract_governance/"))
        candidate = bool(doc.get("contract_id")) and not protected and not doc.get("rust_binding") and (
            doc.get("kind") == "math_contract" or str(doc.get("status")) in {
                "mathematical_wip", "experimental", "proposed", "superseded", "deprecated",
                "retired_historical_source_relocated"})
        if not candidate:
            retained.add(path)
            reason[path] = "source_binding" if doc.get("rust_binding") else "protocol_or_schema"
        elif references.get(path):
            retained.add(path)
            reason[path] = "explicit_consumer_or_reference"
        links = set()
        for token in ID.findall(raw[path].decode()):
            links.update(ids.get(token, ()))
        for name in FILE.findall(raw[path].decode()):
            links.update(names.get(name, ()))
        # Legacy contracts use symbolic boundary names such as ActionLicense
        # and Trace. Treat declared dependency subtrees as references too;
        # absence of a URN must not make their providers appear unused.
        def symbolic(value, in_dependency=False):
            found = set()
            if isinstance(value, dict):
                for key, child in value.items():
                    dependency = in_dependency or key in {
                        "dependencies", "contract_dependencies", "depends_on", "extends",
                        "requires_contracts", "contracts", "upstream_authority", "runtime_required"}
                    found.update(symbolic(child, dependency))
            elif isinstance(value, list):
                for child in value:
                    found.update(symbolic(child, in_dependency))
            elif in_dependency and isinstance(value, str):
                found.update(aliases.get(re.sub(r"[^a-z0-9]", "", value.lower()), ()))
            return found
        links.update(symbolic(doc))
        dependencies[path] = links - {path}
    while True:
        added = set().union(*(dependencies[p] for p in retained)) - retained if retained else set()
        if not added:
            break
        for path in added:
            reason[path] = "contract_dependency"
        retained.update(added)
    rows = []
    for path, doc in sorted(documents.items()):
        binding = doc.get("rust_binding") or {}
        module = str(binding.get("module", "")).replace("::", "/")
        crate = str(binding.get("crate", ""))
        base = root / "omega_engine/crates_rs" / crate / "src"
        binding_exists = None
        if binding:
            binding_exists = any(p.is_file() for p in (base / (module + ".rs"), base / module / "mod.rs"))
            if module in {"", "lib"}:
                binding_exists = (base / "lib.rs").is_file()
        rows.append({"path": path, "sha256": hashlib.sha256(raw[path]).hexdigest(),
                     "contract_id": doc.get("contract_id"), "kind": doc.get("kind"), "status": doc.get("status"),
                     "decision": "retain" if path in retained else "delete",
                     "reason": reason.get(path, "unbound_declaration_outside_consumer_closure"),
                     "binding_file_exists": binding_exists, "references": references.get(path, []),
                     "dependencies": sorted(dependencies[path])})
    return {"schema_version": "omega.contract-usage-census.v1", "authority_effect": "None",
            "scope": "Both YAML corpora; references are dependency evidence, not operational validation.",
            "contracts": rows}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    report = census()
    args.output.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({"contracts": len(report["contracts"]),
                      "deletable": sum(row["decision"] == "delete" for row in report["contracts"])}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
