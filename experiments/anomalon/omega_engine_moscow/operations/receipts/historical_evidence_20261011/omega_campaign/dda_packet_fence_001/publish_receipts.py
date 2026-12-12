"""Copy raw DDA producer bytes with source-bound integrity and explicit failures."""
import hashlib,json,sys
from pathlib import Path
CONFIG=json.loads("{\"baseline\":\"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dda-packet-fence-baseline-1c14a4-001\",\"python\":\"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dda-fence-a67937-python-001\",\"legacy\":\"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dda-fence-a67937-legacy-python-001\",\"mutations\":\"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dda-fence-mutations-a67937-001\",\"setup\":\"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dda-fence-patch-byte-rejection-a67937-001\",\"surface\":\"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dda-fence-a67937-surface-002\",\"surface_failed\":\"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dda-fence-a67937-surface-001\",\"baseline_driver\":\"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dda-packet-fence-baseline-1c14a4.py\",\"mutation_driver\":\"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dda-fence-mutation-a67937.py\",\"setup_driver\":\"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dda-fence-patch-byte-rejection-a67937.py\",\"surface_driver\":\"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dda-fence-a67937-surface-v2.py\",\"surface_failed_driver\":\"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dda-fence-a67937-surface.py\"}")
SOURCE="a679378d22dde5f07ad05f20263fb4b756ebcf93"
TREE="f6aa8bcac42d15ea5d9f2e3f6301dbdeb1a1ff06"
BEFORE="1c14a480965c68607fe533672bb3ad77da9e9894"
BEFORE_TREE="73610348b8dd4b49dd7624cb807704ac4d29c074"
root=Path.cwd().resolve()
dest=(root/"omega_engine_operations/evidence/omega_campaign/dda_packet_fence_001").resolve()
prepared,runs={},[]
def require(ok,message):
    if not ok: raise RuntimeError(message)
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def read(path):
    return json.loads(Path(path).read_bytes())
def copy(path,relative):
    require(relative not in prepared and (dest/relative).resolve().is_relative_to(dest),"COPY_SCOPE")
    prepared[relative]=Path(path).read_bytes()
def retain(directory,prefix,driver=None,source=SOURCE,tree=TREE):
    directory=Path(directory)
    receipt=read(directory/"receipt.json")
    require(receipt["source_commit"]==source and receipt["source_tree"]==tree,"RECEIPT_SOURCE")
    require(receipt["authority_effect"]=="None","AUTHORITY_CEILING")
    if driver:
        require(receipt["runner_sha256"]==sha(Path(CONFIG[driver]).read_bytes()),"DRIVER_BYTES")
    runs.append({"path":prefix,"source_commit":source,"source_tree":tree,"status":receipt["status"],
        "driver":driver+".py" if driver else None})
    copy(directory/"receipt.json",prefix+"/receipt.json")
    for command in receipt["commands"]:
        require(command["failure"] is None,"MISSING_PRODUCER_OUTPUT")
        for stream in ("stdout","stderr"):
            name=command["name"]+"."+stream+".log"
            require(sha((directory/name).read_bytes())==command[stream+"_sha256"],"PRODUCER_BYTES")
            copy(directory/name,prefix+"/"+name)
    for name in ("pytest.junit.xml","pytest.session.json"):
        if (directory/name).is_file(): copy(directory/name,prefix+"/"+name)
require(not dest.exists(),"NEW_CAPSULE_REQUIRED")
require(read(Path(CONFIG["baseline"])/"receipt.json")["status"]=="BASELINE_BYPASS_REPRODUCED","BASELINE_NOT_REPRODUCED")
retain(CONFIG["baseline"],"pre-repair","baseline_driver",BEFORE,BEFORE_TREE)
for name,count in (("python",31),("legacy",28)):
    receipt=read(Path(CONFIG[name])/"receipt.json")
    require(receipt["status"]=="PASS" and receipt["pytest"]["counts"]["passed"]==count,"POSITIVE_BATCH")
    retain(CONFIG[name],name)
journal=read(Path(CONFIG["mutations"])/"journal.json")
require(journal["state"]=="BYTE_IDENTICAL_RESTORATION_PASSED" and journal["pending"] is None,"RESTORATION_INCOMPLETE")
require(len(journal["cases"])==len(journal["completed"])==10 and set(journal["cases"])==set(journal["completed"]),"MUTATION_DENOMINATOR")
for name,case in journal["cases"].items():
    receipt=read(Path(CONFIG["mutations"])/name/"receipt.json")
    require(receipt["status"]=="EXPECTED_BYPASS_REJECTED" and receipt["restoration_status"]=="BYTE_IDENTICAL","MUTATION_UNPROVEN")
    require(receipt["counts"]["executed"]==receipt["counts"]["failed"]==1 and receipt["failing_tests"]==[case["test"]],"WRONG_WITNESS")
    retain(Path(CONFIG["mutations"])/name,"mutations/"+name,"mutation_driver")
for name in ("baseline","restored"):
    receipt=read(Path(CONFIG["mutations"])/name/"receipt.json")
    require(receipt["counts"]["passed"]==25,"RESTORED_POPULATION")
    retain(Path(CONFIG["mutations"])/name,"mutations/"+name,"mutation_driver")
copy(Path(CONFIG["mutations"])/"journal.json","mutations/journal.json")
require(read(Path(CONFIG["setup"])/"receipt.json")["status"]=="SETUP_BYTE_MISMATCH_REFUSED_NO_TEST_CREDIT","SETUP_REJECTION_NOT_RETAINED")
retain(CONFIG["setup"],"setup-byte-rejection","setup_driver")
require(read(Path(CONFIG["surface_failed"])/"receipt.json")["status"]=="FAILED","INITIAL_OBSERVER_FAILURE_LOST")
retain(CONFIG["surface_failed"],"surface-initial-failed","surface_failed_driver")
require(read(Path(CONFIG["surface"])/"receipt.json")["status"]=="SCOPED_TYPE_FENCE_WITH_OPEN_PACKET_OBLIGATIONS","SURFACE_FINDINGS_MISSING")
retain(CONFIG["surface"],"surface","surface_driver")
for name in ("baseline_driver","mutation_driver","setup_driver","surface_driver","surface_failed_driver"):
    copy(CONFIG[name],name+".py")
copy(__file__,"publish_receipts.py")
prepared["report.md"]="# Optimization-safe DDA packet-type admission\n\nAuthorityEffect: None. Windows-only, offline, no native or live-provider claim.\n\nBefore repair: 1c14a480965c68607fe533672bb3ad77da9e9894, tree\n73610348b8dd4b49dd7624cb807704ac4d29c074. Normal Python rejected eight invalid\ncases, but both -O and -OO accepted all eight. Each fresh interpreter made nine\nstandalone observations; these are not nine pytest tests.\n\nRepaired source: a679378d22dde5f07ad05f20263fb4b756ebcf93, tree\nf6aa8bcac42d15ea5d9f2e3f6301dbdeb1a1ff06. The affected clean batches passed\n31 governance/frontend/import-boundary cases and 28 legacy DDA cases.\nA separate isolated baseline and byte-identical restoration each passed the\n25 new packet/frontend cases. These overlapping populations are not additive\ncoverage claims. Python used eight workers, importlib mode and external temp\ndirectories; no skips, setup errors or zero-test populations received credit.\n\nThe historical assert_packet_type_separation name remains callable and returns\nNone on exact-type admission. Explicit DDAPacketTypeError replaces AssertionError\nfor invalid arguments and preserves DDA_PACKET_TYPE_MISMATCH, the expected role\nand AuthorityEffect None. It never formats or reads a rejected input object.\nExact types, not isinstance, reject subclasses and spoofed class attributes.\nPfpFrontendEngine now checks the proposal before reading fields or raw input.\n\nThe four descriptive packet dataclasses, tape validator and versioned DDA dialects\nare AST-identical to the pre-change source. Windows LF rules normalize the three\nedited production files and the new witnesses; this is not a wire-identity change.\nThe unrelated false-green helper is unchanged. Exact-role classes already imply\ndistinct objects, so the removed final alias assertion was redundant.\n\nTen isolated source bypasses each failed its one named, completed pytest witness.\nThe journal contains exact original/replacement anchors and byte-identical restore\ndigests. Removing frontend wiring fails independently of calling the helper.\nThe first frontend patch also lost trailing blank lines; the byte precondition\nrefused it before tests. Its separately captured reproduction has zero test and\nzero mutation-kill credit. The successful retry preserved those bytes.\nThe first surface observer used an incorrect display root and remains FAILED;\nthe corrected observer's successful output is retained separately.\n\nPacket obligations remain open. The unchanged declaration\nurn:omega:contracts:dda_packets:v1.0.0 claims the Rust file-contract schema but\nhas no crate or file binding. Its named missing-field findings remain; no invented\nRust owner or historical identity rewrite hides them. The frontend's nonempty\nfield and substring checks are lexical heuristics, not integrity or semantic proof.\nMutable packet flags and arbitrary authority strings remain descriptive data.\nNested proposal/fidelity bindings, operational schema reconciliation, actual\nsemantic consumers and legacy migration need further implementation.\n\nThe retained Git-object searches are exact pre-change Python literal matches,\nnot a complete transitive or dynamic call graph. No actor license, native workload\ncompletion, release authority, Linux portability, full governance coverage or\nM1-M5 completion is established. Continue the full campaign on draft PR 258.\n".encode("utf-8")
index={"schema":"omega.dda-packet-fence.custody.v1","authority_effect":"None",
 "sources":[{"commit":BEFORE,"tree":BEFORE_TREE},{"commit":SOURCE,"tree":TREE}],
 "runs":runs,"files":[{"path":p,"sha256":sha(raw),"bytes":len(raw)} for p,raw in sorted(prepared.items())]}
dest.mkdir(parents=True)
for p,raw in prepared.items():
    target=dest/p
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_bytes(raw)
(dest/"index.json").write_text(json.dumps(index,indent=2,sort_keys=True)+"\n",encoding="utf-8")
print(json.dumps({"files":len(prepared),"bytes":sum(len(r) for r in prepared.values())}))
