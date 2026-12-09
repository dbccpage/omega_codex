"""Observe isolated DDA bypasses; external apply_patch owns edits and restoration."""
from __future__ import annotations
import hashlib
import importlib.metadata
import json
import os
from pathlib import Path
import platform
import re
import sys
import xml.etree.ElementTree as ET
from omega_engine_operations.use_cases.verification.windows_campaign_preflight import Recorder, PreflightError, git, utc_now
from omega_engine_operations.use_cases.verification.windows_python_campaign_batch import parse_junit, parse_session_stats, combine_counts

SOURCE = "a679378d22dde5f07ad05f20263fb4b756ebcf93"
ROOT = Path("C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/worktrees/omega-campaign-verification-20260904")
OUTPUT = Path("C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dda-fence-mutations-a67937-001")
CASES = json.loads("{\"proposal-check\":{\"path\":\"omega_engine_governance/contracts/dda_packets.py\",\"anchor\":\"    if type(value) is not ProposalEnvelope:\\n\",\"applied\":\"    if False:\\n\",\"test\":\"omega_engine_governance/tests/unit/test_dda_packet_type_fence.py::test_missing_role_has_bounded_named_type_refusal[proposal]\"},\"fidelity-check\":{\"path\":\"omega_engine_governance/contracts/dda_packets.py\",\"anchor\":\"    if type(fp) is not FidelityPacket:\\n\",\"applied\":\"    if False:\\n\",\"test\":\"omega_engine_governance/tests/unit/test_dda_packet_type_fence.py::test_missing_role_has_bounded_named_type_refusal[fidelity]\"},\"obstruction-check\":{\"path\":\"omega_engine_governance/contracts/dda_packets.py\",\"anchor\":\"    if type(odp) is not ObstructionDescentPacket:\\n\",\"applied\":\"    if False:\\n\",\"test\":\"omega_engine_governance/tests/unit/test_dda_packet_type_fence.py::test_missing_role_has_bounded_named_type_refusal[obstruction]\"},\"proposal-exact-class\":{\"path\":\"omega_engine_governance/contracts/dda_packets.py\",\"anchor\":\"    if type(value) is not ProposalEnvelope:\\n\",\"applied\":\"    if not isinstance(value, ProposalEnvelope):\\n\",\"test\":\"omega_engine_governance/tests/unit/test_dda_packet_type_fence.py::test_spoofed_class_is_not_an_exact_packet_type[proposal]\"},\"fidelity-exact-class\":{\"path\":\"omega_engine_governance/contracts/dda_packets.py\",\"anchor\":\"    if type(fp) is not FidelityPacket:\\n\",\"applied\":\"    if not isinstance(fp, FidelityPacket):\\n\",\"test\":\"omega_engine_governance/tests/unit/test_dda_packet_type_fence.py::test_spoofed_class_is_not_an_exact_packet_type[fidelity]\"},\"obstruction-exact-class\":{\"path\":\"omega_engine_governance/contracts/dda_packets.py\",\"anchor\":\"    if type(odp) is not ObstructionDescentPacket:\\n\",\"applied\":\"    if not isinstance(odp, ObstructionDescentPacket):\\n\",\"test\":\"omega_engine_governance/tests/unit/test_dda_packet_type_fence.py::test_spoofed_class_is_not_an_exact_packet_type[obstruction]\"},\"aggregate-proposal-wiring\":{\"path\":\"omega_engine_governance/contracts/dda_packets.py\",\"anchor\":\"    require_proposal_envelope(pe)\\n\",\"applied\":\"    # Isolated mutation: omit proposal-role admission.\\n\",\"test\":\"omega_engine_governance/tests/unit/test_dda_packet_type_fence.py::test_missing_role_has_bounded_named_type_refusal[proposal]\"},\"frontend-proposal-wiring\":{\"path\":\"omega_engine/crates/discrete_deformation_algebra/pfp.py\",\"anchor\":\"        envelope = require_proposal_envelope(envelope)\\n\",\"applied\":\"        # Isolated mutation: omit frontend admission.\\n\",\"test\":\"omega_engine_governance/tests/integration/test_dda_pfp_type_admission.py::test_frontend_rejects_a_valid_looking_subclass_before_heuristic_checks\"},\"optimized-refusal\":{\"path\":\"omega_engine_governance/contracts/dda_packets.py\",\"anchor\":\"        raise DDAPacketTypeError(\\\"proposal\\\")\\n\",\"applied\":\"        assert type(value) is ProposalEnvelope, \\\"DDA_PACKET_TYPE_MISMATCH\\\"\\n\",\"test\":\"omega_engine_governance/tests/unit/test_dda_packet_type_fence.py::test_fresh_interpreter_enforces_all_packet_roles_under_optimization[1]\"},\"refusal-code\":{\"path\":\"omega_engine_governance/contracts/dda_packets.py\",\"anchor\":\"    code = \\\"DDA_PACKET_TYPE_MISMATCH\\\"\\n\",\"applied\":\"    code = \\\"DDA_PACKET_ACCEPTED\\\"\\n\",\"test\":\"omega_engine_governance/tests/unit/test_dda_packet_type_fence.py::test_missing_role_has_bounded_named_type_refusal[proposal]\"}}")
JOURNAL = OUTPUT / "journal.json"
INPUTS = ["omega_engine_governance/contracts/dda_packets.py","omega_engine_governance/contracts/__init__.py","omega_engine/crates/discrete_deformation_algebra/pfp.py","omega_engine_governance/tests/fixtures/dda_packet_type_probe.py","omega_engine_governance/tests/unit/test_dda_packet_type_fence.py","omega_engine_governance/tests/integration/test_dda_pfp_type_admission.py","omega_engine/crates_rs/Cargo.lock"]
FILES = ["omega_engine_governance/tests/unit/test_dda_packet_type_fence.py","omega_engine_governance/tests/integration/test_dda_pfp_type_admission.py"]

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def save(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True)+"\n", encoding="utf-8", newline="\n")

def require(condition, message):
    if not condition:
        raise PreflightError(message)

def clean():
    require(not git(ROOT, "status", "--porcelain=v1", "--untracked-files=all"), "CLEAN_WORKTREE_REQUIRED")

def originals():
    return {p:git(ROOT,"cat-file","blob",SOURCE+":"+p) for p in INPUTS}

require(platform.system() == "Windows", "WINDOWS_REQUIRED")
require(Path.cwd().resolve() == ROOT.resolve(), "DEDICATED_VERIFICATION_ROOT_REQUIRED")
require(git(ROOT,"rev-parse","HEAD").decode().strip() == SOURCE, "EXACT_SOURCE_REQUIRED")
action = sys.argv[1]
name = sys.argv[2] if len(sys.argv)>2 else None

if action == "baseline":
    clean()
    require(not OUTPUT.exists(), "NEW_OUTPUT_REQUIRED")
    OUTPUT.mkdir(parents=True)
    raw_inputs = originals()
    for p, raw in raw_inputs.items():
        require((ROOT/p).read_bytes() == raw, "CHECKOUT_BYTES_DIFFER:"+p)
    journal = {"schema":"omega.dda-packet-mutations.v1", "authority_effect":"None",
        "source_commit":SOURCE, "source_tree":git(ROOT,"rev-parse","HEAD^{tree}").decode().strip(),
        "state":"BASELINE_RUNNING","cases":CASES,"completed":[],"pending":None,
        "original_sha256":{p:sha(raw) for p,raw in raw_inputs.items()},
        "runner_sha256":sha(Path(__file__).read_bytes()),"started_utc":utc_now()}
    save(JOURNAL,journal)
else:
    journal = json.loads(JOURNAL.read_bytes())
    require(journal["source_commit"] == SOURCE and journal["cases"] == CASES, "JOURNAL_IDENTITY")
    require(journal["runner_sha256"] == sha(Path(__file__).read_bytes()), "RUNNER_CHANGED")

if action == "prepare":
    clean()
    require(name in CASES and journal["pending"] is None and name not in journal["completed"], "MUTATION_STATE")
    case = CASES[name]
    raw = (ROOT/case["path"]).read_bytes()
    anchor, applied = case["anchor"].encode(), case["applied"].encode()
    require(sha(raw) == journal["original_sha256"][case["path"]] and raw.count(anchor) == 1, "ANCHOR_PRECONDITION")
    require(raw.replace(anchor,applied) != raw, "MUTATION_MUST_CHANGE_BYTES")
    journal["pending"] = name
    journal["state"] = "PREPARED_BEFORE_EXTERNAL_EDIT"
    save(JOURNAL,journal)
    print("PREPARED",name)
    raise SystemExit(0)

if action == "restore":
    require(name == journal["pending"], "RESTORE_PENDING_IDENTITY")
    clean()
    for p, expected in journal["original_sha256"].items():
        require(sha((ROOT/p).read_bytes()) == expected,"RESTORE_BYTES_DIFFER:"+p)
    receipt_path = OUTPUT/name/"receipt.json"
    receipt = json.loads(receipt_path.read_bytes())
    require(receipt["status"] == "EXPECTED_BYPASS_REJECTED","UNCONFIRMED_KILL")
    receipt["restoration_sha256"] = journal["original_sha256"]
    receipt["restoration_status"] = "BYTE_IDENTICAL"
    save(receipt_path,receipt)
    journal["completed"].append(name)
    journal["pending"] = None
    journal["state"] = "RESTORED_BETWEEN_CASES"
    save(JOURNAL,journal)
    print("RESTORED",name)
    raise SystemExit(0)

require(action in {"baseline","run","final"}, "ACTION_UNSUPPORTED")
case = CASES[name] if action == "run" else None
label = name if case else ("baseline" if action == "baseline" else "restored")
if case:
    require(journal["pending"] == name,"CASE_NOT_PREPARED")
    raw = git(ROOT,"cat-file","blob",SOURCE+":"+case["path"])
    changed = raw.replace(case["anchor"].encode(), case["applied"].encode())
    require(raw.count(case["anchor"].encode()) == 1 and raw != changed,"ANCHOR_CHANGED")
    require((ROOT/case["path"]).read_bytes() == changed,"APPLIED_BYTES_NOT_OBSERVED")
    tracked_changes = git(ROOT,"diff","--name-only").decode().splitlines()
    require(tracked_changes == [case["path"]] and not git(ROOT,"diff","--cached","--name-only"),"MUTATION_SCOPE")
    require(not git(ROOT,"ls-files","--others","--exclude-standard"),"UNTRACKED_SOURCE")
else:
    clean()
    if action == "final":
        require(journal["pending"] is None and set(journal["completed"]) == set(CASES),"CAMPAIGN_CASES_INCOMPLETE")
    for p, expected in journal["original_sha256"].items():
        require(sha((ROOT/p).read_bytes()) == expected,"UNMODIFIED_INPUT_REQUIRED:"+p)

out = OUTPUT/label
require(not out.exists(),"RESULT_EXISTS")
out.mkdir()
recorder = Recorder(out,dict(os.environ, PYTHONDONTWRITEBYTECODE="1",PYTHONUTF8="1",
    PYTHONIOENCODING="utf-8",OPENBLAS_NUM_THREADS="1",OMP_NUM_THREADS="1",MKL_NUM_THREADS="1"))
receipt = {"schema":"omega.dda-packet-mutation-result.v1","authority_effect":"None",
    "source_commit":SOURCE,"source_tree":journal["source_tree"],"tracked_dirty":case is not None,
    "runner_sha256":journal["runner_sha256"],"started_utc":utc_now(),"host":platform.platform(),
    "python":sys.version,"python_executable":sys.executable,"python_binary_sha256":sha(Path(sys.executable).read_bytes()),
    "tools":{v:importlib.metadata.version(v) for v in ("pytest","pytest-xdist","pydantic")},
    "original_sha256":journal["original_sha256"],"commands":recorder.records,"status":"FAILED",
    "nonclaims":["semantic proof","native execution","actor licensing","complete corpus reconciliation","Linux"]}
if case:
    receipt["mutation"] = dict(case, original_sha256=sha(raw),applied_sha256=sha(changed))
try:
    argv = [sys.executable,"-B","-m","pytest","-q","--color=no","-p","no:cacheprovider",
        "-p","omega_engine_operations.use_cases.verification.windows_python_campaign_batch",
        "-n","8","--import-mode=importlib","-o","xfail_strict=true","--basetemp",str(OUTPUT.parent/(OUTPUT.name+"-"+label+"-tmp")),
        "--junitxml",str(out/"pytest.junit.xml"),"--omega-campaign-session-json",str(out/"pytest.session.json"),
        *([case["test"]] if case else FILES)]
    try:
        recorder.run("pytest-witness",argv,ROOT,timeout=300)
    except PreflightError:
        pass
    result = recorder.records[-1]
    counts = combine_counts(parse_junit((out/"pytest.junit.xml").read_bytes()),
        parse_session_stats((out/"pytest.session.json").read_bytes()))
    receipt["counts"] = counts
    cases_xml = list(ET.parse(out/"pytest.junit.xml").iter("testcase"))
    stdout = (out/"pytest-witness.stdout.log").read_text(encoding="utf-8")
    failures = re.findall(r"^FAILED\s+(\S+)",stdout,re.M)
    receipt["failing_tests"] = failures
    require(result["failure"] is None,"PRODUCER_SETUP_FAILURE")
    require(counts["errors"] == counts["skipped"] == counts["xfailed"] == 0,"SETUP_SKIP_OR_XFAIL")
    require(counts["collected"] == counts["executed"] == counts["junit_testcase_records"] > 0,"POPULATION_MISMATCH")
    if case:
        require(result["exit_code"] == 1 and counts["failed"] == counts["executed"] == 1,"EXPECTED_ONE_FAILED_BODY")
        require(failures == [case["test"]],"WRONG_FAILING_TEST")
        require(cases_xml[0].attrib["name"] == case["test"].split("::")[-1],"JUNIT_WITNESS_NAME")
        require((ROOT/case["path"]).read_bytes() == changed,"MUTATION_CHANGED_DURING_RUN")
        receipt["status"] = "EXPECTED_BYPASS_REJECTED"
    else:
        require(result["exit_code"] == 0 and counts["failed"] == 0 and counts["passed"] == counts["executed"] == 25,"EXPECTED_25_POSITIVE_BODIES")
        clean()
        receipt["source_unchanged_after"] = True
        receipt["status"] = "UNMODIFIED_BASELINE_PASSED" if action == "baseline" else "BYTE_IDENTICAL_RESTORATION_PASSED"
        receipt["restoration_sha256"] = journal["original_sha256"]
        journal["state"] = receipt["status"]
        save(JOURNAL,journal)
except (PreflightError,OSError,ValueError) as error:
    receipt["error"] = str(error)
finally:
    receipt["finished_utc"] = utc_now()
    save(out/"receipt.json",receipt)
print(json.dumps({k:receipt.get(k) for k in ("status","counts","failing_tests","error")}))
raise SystemExit(0 if receipt["status"] != "FAILED" else 1)
