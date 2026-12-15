"""Retain a patch-byte setup rejection, with zero test or mutation-kill credit."""
import hashlib, json, os, platform, sys
from pathlib import Path
from omega_engine_operations.use_cases.verification.windows_campaign_preflight import Recorder,PreflightError,git,utc_now
root=Path.cwd()
source="a679378d22dde5f07ad05f20263fb4b756ebcf93"
target="omega_engine/crates/discrete_deformation_algebra/pfp.py"
driver=Path("C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dda-fence-mutation-a67937.py")
out=Path("C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dda-fence-patch-byte-rejection-a67937-001")
if git(root,"rev-parse","HEAD").decode().strip()!=source or out.exists():
    raise PreflightError("EXACT_SOURCE_NEW_OUTPUT")
out.mkdir()
recorder=Recorder(out,dict(os.environ,PYTHONUTF8="1",PYTHONIOENCODING="utf-8"))
raw=git(root,"cat-file","blob",source+":"+target)
case=json.loads("{\"path\":\"omega_engine/crates/discrete_deformation_algebra/pfp.py\",\"anchor\":\"        envelope = require_proposal_envelope(envelope)\\n\",\"applied\":\"        # Isolated mutation: omit frontend admission.\\n\",\"test\":\"omega_engine_governance/tests/integration/test_dda_pfp_type_admission.py::test_frontend_rejects_a_valid_looking_subclass_before_heuristic_checks\"}")
expected=raw.replace(case["anchor"].encode(),case["applied"].encode())
observed=(root/target).read_bytes()
receipt={"schema":"omega.dda-patch-setup-rejection.v1","authority_effect":"None","source_commit":source,
 "source_tree":git(root,"rev-parse","HEAD^{tree}").decode().strip(),"host":platform.platform(),
 "runner_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),"commands":recorder.records,
 "target":target,"expected_applied_sha256":hashlib.sha256(expected).hexdigest(),
 "observed_applied_sha256":hashlib.sha256(observed).hexdigest(),
 "only_trailing_newlines_differ":observed.rstrip(b"\n")==expected.rstrip(b"\n"),
 "expected_trailing_newlines":len(expected)-len(expected.rstrip(b"\n")),
 "observed_trailing_newlines":len(observed)-len(observed.rstrip(b"\n")),
 "completed_test_bodies":0,"mutation_kills":0,"status":"FAILED","started_utc":utc_now()}
try:
    try:
        recorder.run("byte-precondition",[sys.executable,"-B","-c",
          "import runpy,sys;sys.argv="+repr([str(driver),"run","frontend-proposal-wiring"])+";runpy.run_path(sys.argv[0],run_name='__main__')"],root)
    except PreflightError:
        pass
    cmd=recorder.records[-1]
    stderr=(out/"byte-precondition.stderr.log").read_text(encoding="utf-8")
    if cmd["exit_code"]!=1 or cmd["failure"] is not None or "APPLIED_BYTES_NOT_OBSERVED" not in stderr:
        raise PreflightError("WRONG_SETUP_REFUSAL")
    if not receipt["only_trailing_newlines_differ"] or observed==expected:
        raise PreflightError("WRONG_BYTE_MISMATCH")
    receipt["status"]="SETUP_BYTE_MISMATCH_REFUSED_NO_TEST_CREDIT"
finally:
    receipt["finished_utc"]=utc_now()
    (out/"receipt.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n",encoding="utf-8")
print(receipt["status"])
raise SystemExit(0 if receipt["status"]!="FAILED" else 1)
