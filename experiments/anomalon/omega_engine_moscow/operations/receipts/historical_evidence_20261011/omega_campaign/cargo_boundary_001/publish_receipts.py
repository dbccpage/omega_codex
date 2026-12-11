"""Publish exact captured bytes; never relabel historical failed observations."""
import hashlib
import json
import shutil
from pathlib import Path

CONFIG = json.loads(r'''{"cleanup":{"source":"3101042d666165894e52eca078833256428a84b9","tree":"e06b929c812b3215deab0c5b7e21a862cbbdf456","directories":{"native":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/born-cleanup-310104-native-001","python":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/born-cleanup-310104-python-001"},"drivers":{"native_driver.py":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/born-cleanup-310104-driver.py"}},"boundary":{"source":"7e104d0834badebc45d649119bf501bc78d70cb7","tree":"cebe8fe19d901a49c5fd7835ce9cecc70a7d3362","directories":{"native":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/cargo-boundary-7e104d-native-001","python":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/cargo-boundary-7e104d-python-001","bindings":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/binding-7e104d-001","mutations":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/cargo-boundary-mutations-7e104d-001"},"drivers":{"native_driver.py":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/cargo-boundary-7e104d-driver.py","binding_driver.py":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/binding-7e104d-driver.py","mutation_driver.py":"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/cargo-boundary-mutation-7e104d-driver.py"}}}''')
ROOT = Path.cwd().resolve()
DEST = ROOT / "omega_engine_operations/evidence/omega_campaign/cargo_boundary_001"

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

if DEST.exists():
    raise SystemExit("NEW_CAPSULE_REQUIRED")
prepared = {}
excluded = []
for group, config in CONFIG.items():
    for category, origin in config["directories"].items():
        base = Path(origin).resolve()
        if not base.is_dir() or base.is_relative_to(ROOT):
            raise SystemExit("EXTERNAL_CAPTURE_REQUIRED: " + str(base))
        for path in sorted(base.rglob("*")):
            if not path.is_file():
                continue
            if path.is_symlink() or not path.resolve().is_relative_to(base):
                raise SystemExit("UNSAFE_CAPTURE_PATH")
            relative = group + "/" + category + "/" + path.relative_to(base).as_posix()
            raw = path.read_bytes()
            if path.name == "native.stdin.json":
                excluded.append({"path": relative, "sha256": sha(raw), "bytes": len(raw), "reason": "Reconstruct from the pinned Git inputs; raw input is not copied."})
                continue
            if relative in prepared:
                raise SystemExit("DUPLICATE_CAPTURE_PATH")
            prepared[relative] = raw
    for relative, origin in config["drivers"].items():
        prepared[group + "/" + relative] = Path(origin).read_bytes()
    receipts = [p for p in prepared if p.startswith(group + "/") and p.endswith("/receipt.json")]
    for relative in receipts:
        receipt = json.loads(prepared[relative])
        if receipt["source_commit"] != config["source"] or receipt["source_tree"] != config["tree"] or receipt["authority_effect"] != "None":
            raise SystemExit("RECEIPT_SOURCE_MISMATCH: " + relative)
        parent = relative.rsplit("/", 1)[0]
        for command in receipt.get("commands", []):
            for stream in ("stdout", "stderr"):
                key = parent + "/" + command["name"] + "." + stream + ".log"
                if sha(prepared[key]) != command[stream + "_sha256"]:
                    raise SystemExit("PRODUCER_OUTPUT_MISMATCH: " + key)
prepared["publish_receipts.py"] = Path(__file__).read_bytes()
prepared["report.md"] = (
    "# Cargo-boundary checkpoint custody\n\n"
    "AuthorityEffect: None. Windows-only, offline and source-specific.\n\n"
    "- Cleanup 3101042d666165894e52eca078833256428a84b9: 187 library tests, "
    "11 Python tests and all-target Clippy passed. This is an affected replay, not whole-package closure.\n"
    "- Boundary 7e104d0834badebc45d649119bf501bc78d70cb7: 231 native tests executed, "
    "230 passed; the nine-unregistered-declaration gate remains failed. Ten Python tests "
    "and all-target Clippy passed.\n"
    "- The actual direct-package guard was bypassed in an isolated worktree. Its table-alias "
    "negative failed by assertion, not setup. Byte-identical restoration passed all ten boundary tests.\n"
    "- The refreshed full-input audit is STATIC_INCOMPLETE: 21 reviewed bindings, "
    "1,395 unbound of 1,416 Rust sources. No finding targets a reviewed source/document. "
    "Static coverage is not runtime authority.\n\n"
    "The migration retires three duplicate/lexical test nodes and adds ten Cargo-aware nodes. "
    "No historical raw output is overwritten. The earlier Born survivor remains in born_native_001.\n\n"
    "Other metadata-predicate bypass experiments and all remaining campaign acceptance remain "
    "open. No transitive import, actor licensing, native workload, Linux, live-provider or "
    "campaign-completion claim is made here.\n"
).encode()
index = {"schema": "omega.cargo-boundary.custody.v1", "authority_effect": "None",
         "sources": {g: {"commit": c["source"], "tree": c["tree"]} for g, c in CONFIG.items()},
         "excluded_inputs": excluded,
         "files": [{"path": p, "sha256": sha(raw), "bytes": len(raw)} for p, raw in sorted(prepared.items())]}
DEST.mkdir(parents=True)
for relative, raw in prepared.items():
    target = DEST / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(raw)
(DEST / "index.json").write_text(json.dumps(index, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"files": len(prepared), "bytes": sum(map(len, prepared.values())), "destination": str(DEST)}))
