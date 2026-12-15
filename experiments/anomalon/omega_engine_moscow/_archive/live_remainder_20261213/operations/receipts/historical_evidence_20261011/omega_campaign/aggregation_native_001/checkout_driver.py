"""Exact Git checkout byte-policy probe; no global Git settings are changed."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import sys
from omega_engine_operations.use_cases.verification.windows_campaign_preflight import Recorder, PreflightError, git, utc_now

SOURCE = "48211c66f0006f268adada079db0af7133b7b89e"
PATHS = json.loads(r'''["omega_engine/crates_rs/omega_functional/src/aggregation.rs","omega_engine_governance/contracts/contracts_omega_engine_crates/functional/finite_graph_aggregation.contract.yaml","omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/meta_theory/aggregation_functional.contract.yaml","omega_engine/crates_rs/omega_functional/src/factory.rs","omega_engine/crates_rs/omega_functional/src/gamma2.rs","omega_engine_governance/contracts/contracts_omega_engine_crates/functional/checked_functional_factory.contract.yaml","omega_engine_governance/contracts/contracts_omega_engine_crates/functional/exact_gamma2_admission.contract.yaml","omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/meta_theory/functional_factory.contract.yaml","omega_engine_operations/use_cases/verification/functional_factory_vectors.py","omega_engine/crates_rs/omega_functional/tests/fixtures/functional_factory_vectors.json"]''')
ANCHOR = b"omega_engine/crates_rs/omega_functional/src/aggregation.rs text eol=lf"
APPLIED = b"# isolated loss of aggregation checkout byte policy"
p = argparse.ArgumentParser()
p.add_argument("--case", choices=("baseline", "mutation", "restored"), required=True)
p.add_argument("--output", type=Path, required=True)
a = p.parse_args()
root, output = Path.cwd().resolve(), a.output.resolve()
if platform.system() != "Windows" or not (root / ".git").is_file() or git(root, "rev-parse", "HEAD").decode().strip() != SOURCE:
    raise PreflightError("EXACT_OWNED_WINDOWS_WORKTREE_REQUIRED")
if output.exists() or output.is_relative_to(root):
    raise PreflightError("NEW_EXTERNAL_OUTPUT_REQUIRED")
def sha(raw): return hashlib.sha256(raw).hexdigest()
original = git(root, "cat-file", "blob", SOURCE + ":.gitattributes")
actual = (root / ".gitattributes").read_bytes()
status = git(root, "status", "--porcelain=v1", "-z", "--untracked-files=all")
mutation = a.case == "mutation"
if mutation:
    if original.count(ANCHOR) != 1 or actual != original.replace(ANCHOR, APPLIED) or status != b" M .gitattributes\0":
        raise PreflightError("EXACT_ATTRIBUTE_MUTATION_REQUIRED")
elif status or original != actual:
    raise PreflightError("CLEAN_BYTE_IDENTICAL_ATTRIBUTES_REQUIRED")
output.mkdir(parents=True)
export = output / "export"
export.mkdir()
recorder = Recorder(output, dict(os.environ, PYTHONUTF8="1", PYTHONIOENCODING="utf-8"))
r = {"schema": "omega.windows-checkout-byte-policy.v1", "authority_effect": "None",
     "source_commit": SOURCE, "source_tree": git(root, "rev-parse", "HEAD^{tree}").decode().strip(),
     "host": platform.platform(), "python": sys.version, "python_executable": sys.executable,
     "runner_sha256": sha(Path(__file__).read_bytes()), "started_utc": utc_now(),
     "tracked_dirty": mutation, "untracked_paths": [], "case": a.case, "status": "FAILED",
     "commands": recorder.records, "files": [], "nonclaims": ["native compilation or behavioral acceptance", "whole-repository byte policy", "Linux", "M1-M5 completion"],
     "lockfiles": {"omega_engine/crates_rs/Cargo.lock": sha((root / "omega_engine/crates_rs/Cargo.lock").read_bytes())},
     "mutation": {"path": ".gitattributes", "anchor": ANCHOR.decode(), "applied": APPLIED.decode(),
                  "original_sha256": sha(original), "applied_sha256": sha(actual)} if mutation else None,
     "restoration_sha256": sha(original) if not mutation else None}
try:
    recorder.run("git-version", ["git", "--version"], root)
    recorder.run("attributes", ["git", "check-attr", "text", "eol", "--", *PATHS], root)
    recorder.run("autocrlf-export", ["git", "-c", "core.autocrlf=true", "-c", "core.eol=crlf",
                 "checkout-index", "--prefix=" + export.as_posix() + "/", "--", *PATHS], root)
    for path in PATHS:
        expected = git(root, "cat-file", "blob", SOURCE + ":" + path)
        exported = (export / path).read_bytes()
        r["files"].append({"path": path, "source_sha256": sha(expected), "exported_sha256": sha(exported),
                           "source_bytes": len(expected), "exported_bytes": len(exported), "equal": expected == exported})
    mismatched = [row["path"] for row in r["files"] if not row["equal"]]
    expected_mismatch = ["omega_engine/crates_rs/omega_functional/src/aggregation.rs"] if mutation else []
    if mismatched != expected_mismatch:
        raise PreflightError("UNEXPECTED_CHECKOUT_BYTE_DIFFERENCES")
    if (root / ".gitattributes").read_bytes() != actual:
        raise PreflightError("ATTRIBUTES_CHANGED_DURING_CHECK")
    r["refusal"] = "CHECKOUT_BYTES_CHANGED" if mutation else None
    r["status"] = "EXPECTED_BYPASS_REJECTED" if mutation else ("UNMODIFIED_BASELINE_PASSED" if a.case == "baseline" else "BYTE_IDENTICAL_RESTORATION_PASSED")
    r["verified_files"] = len(r["files"])
except (PreflightError, OSError, ValueError) as error:
    r["error"] = str(error)
finally:
    r["finished_utc"] = utc_now()
    (output / "receipt.json").write_text(json.dumps(r, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({k: r.get(k) for k in ("status", "refusal", "verified_files", "error")}))
raise SystemExit(0 if r["status"] != "FAILED" else 1)
