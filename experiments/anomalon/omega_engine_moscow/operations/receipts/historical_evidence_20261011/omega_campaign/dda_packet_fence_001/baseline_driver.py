"""Reproduce optimized-Python packet-fence bypass at the exact pre-repair source."""
import hashlib
import importlib.metadata
import json
import os
from pathlib import Path
import platform
import sys
from omega_engine_operations.use_cases.verification.windows_campaign_preflight import Recorder, PreflightError, git, utc_now

SOURCE = "1c14a480965c68607fe533672bb3ad77da9e9894"
OUTPUT = Path("C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dda-packet-fence-baseline-1c14a4-001")
CHILD = "import json, sys\nsys.path.insert(0, sys.argv[1])\nfrom omega_engine_governance.contracts.dda_packets import (\n    ProposalEnvelope, CochainComplexData, FidelityPacket, ObstructionDescentPacket,\n    assert_packet_type_separation,\n)\npe = ProposalEnvelope(\"p\", \"f\", \"0\"*64, \"1\"*64, \"fixture://p\")\nfp = FidelityPacket(pe, \"fixture-verifier\", False, False, \"unverified fixture\")\nodp = ObstructionDescentPacket(\"o\", CochainComplexData([], [], {}), \"fixture-observer\")\nclass ChildProposal(ProposalEnvelope):\n    pass\nclass SpoofProposal:\n    @property\n    def __class__(self):\n        return ProposalEnvelope\nclass NoAttributeAccess:\n    def __getattribute__(self, name):\n        raise RuntimeError(\"TYPE_FENCE_READ_UNTRUSTED_ATTRIBUTE\")\ncases = [\n    (\"valid_exact_types\", (pe,fp,odp), True),\n    (\"missing_proposal\", (None,fp,odp), False),\n    (\"missing_fidelity\", (pe,None,odp), False),\n    (\"missing_obstruction\", (pe,fp,None), False),\n    (\"alias_roles\", (pe,pe,odp), False),\n    (\"swapped_roles\", (pe,odp,fp), False),\n    (\"subclass\", (ChildProposal(\"p\",\"f\",\"0\"*64,\"1\"*64,\"fixture://p\"),fp,odp), False),\n    (\"spoofed_class\", (SpoofProposal(),fp,odp), False),\n    (\"no_attribute_access\", (NoAttributeAccess(),fp,odp), False),\n]\nobservations = []\nfor name, args, expected in cases:\n    try:\n        returned = assert_packet_type_separation(*args)\n    except (AssertionError, TypeError) as error:\n        observations.append({\"case\":name,\"expected_accept\":expected,\"accepted\":False,\n            \"exception\":type(error).__name__,\"code\":getattr(error,\"code\",None)})\n    else:\n        observations.append({\"case\":name,\"expected_accept\":expected,\"accepted\":True,\n            \"returned_none\": returned is None})\nbypasses = [r[\"case\"] for r in observations if r[\"accepted\"] != r[\"expected_accept\"]]\nprint(json.dumps({\"schema\":\"omega.dda-packet-type-probe.v1\",\"authority_effect\":\"None\",\n    \"optimized\":sys.flags.optimize,\"observations\":observations,\"bypasses\":bypasses,\n    \"status\":\"BYPASS_OBSERVED\" if bypasses else \"TYPE_FENCE_ENFORCED\"}))\nraise SystemExit(1 if bypasses else 0)\n"
root = Path.cwd().resolve()
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
if platform.system() != "Windows" or git(root,"rev-parse","HEAD").decode().strip() != SOURCE or git(root,"status","--porcelain=v1","--untracked-files=all"):
    raise PreflightError("CLEAN_EXACT_WINDOWS_SOURCE_REQUIRED")
if OUTPUT.exists() or OUTPUT.is_relative_to(root):
    raise PreflightError("NEW_EXTERNAL_OUTPUT_REQUIRED")
OUTPUT.mkdir(parents=True)
recorder = Recorder(OUTPUT, dict(os.environ, PYTHONUTF8="1", PYTHONIOENCODING="utf-8"))
inputs = ["omega_engine_governance/contracts/dda_packets.py","omega_engine_governance/contracts/__init__.py","omega_engine/crates_rs/Cargo.lock"]
receipt = {"schema":"omega.dda-packet-type-baseline.v1","authority_effect":"None",
    "source_commit":SOURCE,"source_tree":git(root,"rev-parse","HEAD^{tree}").decode().strip(),
    "tracked_dirty":False,"untracked_paths":[],"host":platform.platform(),"started_utc":utc_now(),
    "python":sys.version,"python_executable":sys.executable,"python_binary_sha256":sha(Path(sys.executable).read_bytes()),
    "pydantic":importlib.metadata.version("pydantic"),"runner_sha256":sha(Path(__file__).read_bytes()),
    "child_source_sha256":sha(CHILD.encode()),"input_sha256":{p:sha(git(root,"cat-file","blob",SOURCE+":"+p)) for p in inputs},
    "commands":recorder.records,"observations":[],"status":"FAILED",
    "nonclaims":["pytest cases","semantic or authority validation","all production call sites wired","Linux","campaign completion"]}
try:
    for name, flags, level in [("normal",[],0),("optimized",["-O"],1),("optimized-no-docstrings",["-OO"],2)]:
        try:
            recorder.run(name,[sys.executable,"-I","-B","-X","utf8",*flags,"-c",CHILD,str(root)],root)
        except PreflightError:
            pass
        command = recorder.records[-1]
        data = json.loads((OUTPUT/(name+".stdout.log")).read_bytes())
        if command["failure"] is not None or data["optimized"] != level or len(data["observations"]) != 9:
            raise PreflightError("PROBE_SETUP_OR_POPULATION_FAILURE")
        expected = [] if level == 0 else [r["case"] for r in data["observations"] if not r["expected_accept"]]
        if data["bypasses"] != expected or command["exit_code"] != (0 if level == 0 else 1):
            raise PreflightError("UNEXPECTED_BASELINE_BEHAVIOR")
        receipt["observations"].append({"name":name,"optimized":level,"cases":9,"bypasses":data["bypasses"]})
    if git(root,"status","--porcelain=v1","--untracked-files=all"):
        raise PreflightError("SOURCE_CHANGED")
    receipt["source_unchanged_after"] = True
    receipt["status"] = "BASELINE_BYPASS_REPRODUCED"
except (PreflightError,OSError,ValueError) as error:
    receipt["error"] = str(error)
finally:
    receipt["finished_utc"] = utc_now()
    (OUTPUT/"receipt.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n",encoding="utf-8")
print(json.dumps({k:receipt.get(k) for k in ("status","observations","error")}))
raise SystemExit(0 if receipt["status"] == "BASELINE_BYPASS_REPRODUCED" else 1)
