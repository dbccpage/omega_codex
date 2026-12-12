"""Observe externally applied Python generation mutations. Never edits source."""
import argparse
import hashlib
import importlib.metadata
import json
import os
from pathlib import Path
import platform
import sys
import xml.etree.ElementTree as ET
from omega_engine_operations.use_cases.verification.windows_campaign_preflight import Recorder, PreflightError, git, utc_now

SOURCE = "59be9dc9d2ff0fe6227b07a81f3d6d717e9a5f4d"
PATH = "omega_engine_operations/use_cases/verification/omega_contract_projections.py"
TEST = "omega_engine_operations/tests/unit/test_omega_contract_projections.py"
CASES = json.loads(r'''{"law-preservation":["return current == prior","return True  # isolated law-preservation bypass","test_dependency_addition_review_preserves_every_other_law_and_old_edge[law]"],"old-edges":["if not set(old) < set(new) or [value for value in new if value in old] != old:","if False:  # isolated old-edge preservation bypass","test_dependency_addition_review_preserves_every_other_law_and_old_edge[remove]"],"self-edge":["or value == before.get(\"contract_id\")","or False  # isolated self-edge bypass","test_dependency_addition_review_preserves_every_other_law_and_old_edge[self]"],"duplicate-edge":["if len(values) != len(set(values)):","if False:  # isolated duplicate-edge bypass","test_dependency_addition_review_preserves_every_other_law_and_old_edge[duplicate]"],"urn-identity":["or re.fullmatch(r\"urn:omega:[A-Za-z0-9_:.-]+\", value) is None","or False  # isolated URN identity bypass","test_dependency_addition_review_preserves_every_other_law_and_old_edge[non-urn]"]}''')
def sha(raw): return hashlib.sha256(raw).hexdigest()
p = argparse.ArgumentParser()
p.add_argument("--case", choices=[*CASES, "restored"], required=True)
p.add_argument("--output", type=Path, required=True)
a = p.parse_args()
root, output = Path.cwd().resolve(), a.output.resolve()
if platform.system() != "Windows" or not (root / ".git").is_file():
    raise PreflightError("OWNED_WINDOWS_LINKED_WORKTREE_REQUIRED")
if git(root, "rev-parse", "HEAD").decode().strip() != SOURCE:
    raise PreflightError("EXACT_SOURCE_REQUIRED")
if output.exists() or output.is_relative_to(root):
    raise PreflightError("NEW_EXTERNAL_OUTPUT_REQUIRED")
original = git(root, "cat-file", "blob", SOURCE + ":" + PATH)
before = (root / PATH).read_bytes()
status = git(root, "status", "--porcelain=v1", "-z", "--untracked-files=all")
mutation = None
if a.case == "restored":
    if status or before != original:
        raise PreflightError("BYTE_IDENTICAL_CLEAN_RESTORATION_REQUIRED")
else:
    anchor, applied, expected = CASES[a.case]
    if original.count(anchor.encode()) != 1:
        raise PreflightError("UNIQUE_PRODUCTION_ANCHOR_REQUIRED")
    altered = original.replace(anchor.encode(), applied.encode())
    if before != altered or altered == original or status != b" M " + PATH.encode() + b"\0":
        raise PreflightError("ONLY_EXACT_DECLARED_MUTATION_MAY_BE_DIRTY")
    mutation = {"path": PATH, "anchor": anchor, "applied": applied, "expected_failure": expected,
                "original_sha256": sha(original), "applied_sha256": sha(altered)}
output.mkdir(parents=True)
recorder = Recorder(output, dict(os.environ, PYTHONUTF8="1", PYTHONIOENCODING="utf-8", PYTHONDONTWRITEBYTECODE="1"))
receipt = {
    "schema_version": "omega.projection-dependency-review.mutation.v1", "authority_effect": "None",
    "source_commit": SOURCE, "source_tree": git(root, "rev-parse", "HEAD^{tree}").decode().strip(),
    "name": a.case, "host": platform.platform(), "python": sys.version, "python_executable": sys.executable,
    "dependencies": {n: importlib.metadata.version(n) for n in ("pytest", "pytest-xdist", "PyYAML")},
    "tracked_dirty": mutation is not None, "untracked_paths": [], "mutation": mutation,
    "runner_sha256": sha(Path(__file__).read_bytes()), "commands": recorder.records,
    "started_utc": utc_now(), "status": "FAILED", "populations": [],
    "restoration_sha256": {PATH: sha(original)} if mutation is None else None,
    "lockfiles": {"omega_engine/crates_rs/Cargo.lock": sha((root / "omega_engine/crates_rs/Cargo.lock").read_bytes())},
    "nonclaims": ["operational contract acceptance", "M1-M5 completion", "native workloads", "Linux", "live providers"],
}
try:
    selected = TEST + ("::" + mutation["expected_failure"] if mutation else "")
    argv = [sys.executable, "-B", "-m", "pytest", "-q", "-p", "no:cacheprovider", "-n", "8", "--import-mode=importlib", "-o", "xfail_strict=true", "--basetemp", str(output / "pytest-tmp"), "--junitxml", str(output / "pytest.junit.xml"), selected]
    try: recorder.run("python-witness", argv, root)
    except PreflightError:
        if mutation is None: raise
    command = recorder.records[-1]
    cases = list(ET.parse(output / "pytest.junit.xml").iter("testcase"))
    failures = [c.get("name") for c in cases if c.find("failure") is not None]
    if command["failure"] is not None or any(c.find("error") is not None or c.find("skipped") is not None for c in cases):
        raise PreflightError("PYTEST_SETUP_FAILURE_OR_SKIP")
    if mutation:
        if command["exit_code"] != 1 or len(cases) != 1 or failures != [mutation["expected_failure"]]:
            raise PreflightError("EXPECTED_BYPASS_NOT_REJECTED")
    elif command["exit_code"] != 0 or len(cases) != 78 or failures:
        raise PreflightError("RESTORED_WITNESSES_FAILED")
    receipt["populations"].append({"name": "python-witness", "collected": len(cases), "executed": len(cases), "failed": len(failures), "passed": len(cases)-len(failures), "failing_tests": failures})
    if (root / PATH).read_bytes() != before:
        raise PreflightError("SOURCE_CHANGED_DURING_WITNESS")
    receipt["status"] = "EXPECTED_BYPASS_REJECTED" if mutation else "BYTE_IDENTICAL_RESTORATION_PASSED"
except (PreflightError, OSError, ValueError) as error:
    receipt["error"] = str(error)
finally:
    receipt["finished_utc"] = utc_now()
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"status": receipt["status"], "populations": receipt["populations"], "error": receipt.get("error")}))
raise SystemExit(0 if receipt["status"] != "FAILED" else 1)
