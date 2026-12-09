"""Record exact pre-change references, current decisions and unchanged packet data."""
import ast, hashlib, json, os, platform
from pathlib import Path
from omega_engine_operations.use_cases.verification.windows_campaign_preflight import Recorder,PreflightError,git,utc_now
from omega_engine_governance.contracts.contract_corpus import corpus_item_from_bytes,validate_file_contract_item
SOURCE="a679378d22dde5f07ad05f20263fb4b756ebcf93"
BEFORE="1c14a480965c68607fe533672bb3ad77da9e9894"
root=Path.cwd().resolve()
out=Path("C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/dda-fence-a67937-surface-002")
document="omega_engine_governance/contracts/contracts_omega_engine_crates/mathematics/discrete_deformation_algebra/dda_packets.contract.yaml"
packet="omega_engine_governance/contracts/dda_packets.py"
frontend="omega_engine/crates/discrete_deformation_algebra/pfp.py"
def require(ok,message):
    if not ok: raise PreflightError(message)
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def blob(source,path):
    return git(root,"cat-file","blob",source+":"+path)
require(platform.system()=="Windows" and git(root,"rev-parse","HEAD").decode().strip()==SOURCE,"EXACT_WINDOWS_SOURCE")
require(not git(root,"status","--porcelain=v1","--untracked-files=all") and not out.exists(),"CLEAN_SOURCE_NEW_OUTPUT")
out.mkdir()
recorder=Recorder(out,dict(os.environ,PYTHONUTF8="1",PYTHONIOENCODING="utf-8"))
receipt={"schema":"omega.dda-type-admission-surface.v1","authority_effect":"None","source_commit":SOURCE,
 "source_tree":git(root,"rev-parse","HEAD^{tree}").decode().strip(),"before_commit":BEFORE,
 "before_tree":git(root,"rev-parse",BEFORE+"^{tree}").decode().strip(),"tracked_dirty":False,
 "runner_sha256":sha(Path(__file__).read_bytes()),"host":platform.platform(),"started_utc":utc_now(),
 "commands":recorder.records,"queries":[],"status":"FAILED","packet_schema_reconciliation":"OPEN"}
try:
    for i,literal in enumerate(("assert_packet_type_separation","PfpFrontendEngine","FidelityPacket")):
        try:
            raw=recorder.run("baseline-reference-"+str(i),["git","grep","-l","-z","-F",literal,BEFORE,"--","*.py"],root)
        except PreflightError:
            require(recorder.records[-1]["exit_code"]==1 and recorder.records[-1]["failure"] is None,"QUERY_FAILED")
            raw=(out/("baseline-reference-"+str(i)+".stdout.log")).read_bytes()
        hits=[p.decode().removeprefix(BEFORE+":") for p in raw.split(b"\0") if p]
        require(len(hits)==len(set(hits)) and hits==sorted(hits),"QUERY_DUPLICATES_OR_ORDER")
        receipt["queries"].append({"literal":literal,"source_commit":BEFORE,"scope":"TRACKED_PYTHON_LITERAL_MATCHES_NOT_CALL_GRAPH",
            "hits":[{"path":p,"blob_oid":git(root,"rev-parse",BEFORE+":"+p).decode().strip(),"sha256":sha(blob(BEFORE,p))} for p in hits]})
    old_doc,new_doc=blob(BEFORE,document),blob(SOURCE,document)
    require(old_doc==new_doc,"LEGACY_DECLARATION_CHANGED")
    item=corpus_item_from_bytes(root / document,new_doc,display_root=root)
    issues=validate_file_contract_item(item)
    receipt["declaration"]={"path":document,"sha256":sha(new_doc),
        "contract_id":item.parsed["contract_id"],"schema":item.parsed["schema_version"],
        "disposition":"RETAIN_IDENTITY_PENDING_VERSIONED_PYTHON_PACKET_SCHEMA_RECONCILIATION",
        "findings":[{"code":i.code,"severity":i.severity,"detail":i.message} for i in issues]}
    require(sorted(i.message for i in issues if i.code=="MISSING_FIELD")==["Missing required field: crate","Missing required field: file"],"SCHEMA_FINDINGS_CHANGED")
    old=ast.parse(blob(BEFORE,packet)); new=ast.parse(blob(SOURCE,packet))
    names=("ProposalEnvelope","CochainComplexData","FidelityPacket","ObstructionDescentPacket","DDATapeValidationError","DDATapeDFA")
    rows=[]
    for name in names:
        old_node=next(n for n in old.body if getattr(n,"name",None)==name)
        new_node=next(n for n in new.body if getattr(n,"name",None)==name)
        dump=ast.dump(old_node,include_attributes=False)
        require(dump==ast.dump(new_node,include_attributes=False),"UNRELATED_PACKET_NODE_CHANGED:"+name)
        rows.append({"node":name,"ast_sha256":sha(dump.encode()),"unchanged":True})
    receipt["unchanged_packet_nodes"]=rows
    old_pfp,new_pfp=ast.parse(blob(BEFORE,frontend)),ast.parse(blob(SOURCE,frontend))
    old_false=next(n for n in old_pfp.body if getattr(n,"name",None)=="false_green_blocked")
    new_false=next(n for n in new_pfp.body if getattr(n,"name",None)=="false_green_blocked")
    require(ast.dump(old_false)==ast.dump(new_false),"UNRELATED_FALSE_GREEN_CHANGED")
    receipt["frontend"]={"path":frontend,"producer":"PfpFrontendEngine.verify_proposal",
        "enforcement":"require_proposal_envelope before first field or raw-input access",
        "consumer":"untrusted FidelityPacket returned to caller; no accepted evaluation or workload completion derived",
        "remaining_findings":[
          "nonempty payload reference and digest are shape heuristics, not digest verification",
          "substring checks do not establish semantic soundness",
          "mutable packet fields and arbitrary authority strings are descriptive data, not trusted capabilities",
          "nested fidelity/proposal and obstruction presentation bindings need independent enforcement",
          "legacy implementation remains until owned migration and real native workload checkpoint"
        ]}
    receipt["scope_nonclaims"]=["not complete transitive or dynamic import inventory","not schema reconciliation",
        "not native execution","not actor licensing","not authority verification","not full M1-M5 acceptance"]
    require(not git(root,"status","--porcelain=v1","--untracked-files=all"),"SOURCE_CHANGED")
    receipt["source_unchanged_after"]=True
    receipt["status"]="SCOPED_TYPE_FENCE_WITH_OPEN_PACKET_OBLIGATIONS"
except (PreflightError, ValueError, OSError) as error:
    receipt["error"]=str(error)
    raise
finally:
    receipt["finished_utc"]=utc_now()
    (out/"receipt.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n",encoding="utf-8")
print(json.dumps({k:receipt[k] for k in ("status","declaration","unchanged_packet_nodes")}))
