"""Step 0: one dry-runnable round. AuthorityEffect: None.
holds_on: constructor prompt contains no antibody definition text (host-checked,
refused on leak); host harness is code (crucible extract+run via subprocess);
raw replies preserved byte-for-byte; next_round.yaml host-checked via crucible
check-yaml plus required keys, failure is a typed refusal terminal, no repair;
paid models refused before any call unless allow_paid. Default CLI is --dry-run.
Does not establish: any research result, debate quality, or model quality.
"""
from __future__ import annotations
import hashlib, importlib.util, json, re, subprocess, sys
from dataclasses import dataclass, field
from pathlib import Path
from .errors import Refusal, ProviderFailure
@dataclass
class Seat:
    name:str; model_id:str; prompt_file:str=""
@dataclass
class Reply:
    text:str; usage:dict=field(default_factory=dict); finish:str="stop"; model_id:str=""
class FakeProvider:
    """Canned/scriptable provider. script: seat name -> list of str|Reply|Exception."""
    def __init__(self, script=None, default="canned reply"):
        self.script={k:list(v) for k,v in (script or {}).items()}; self.default=default; self.calls=[]
    def call(self, seat, prompt):
        self.calls.append((seat.name,prompt))
        q=self.script.get(seat.name)
        item=q.pop(0) if q else self.default
        if isinstance(item,Exception): raise item
        if isinstance(item,Reply): return item
        return Reply(str(item),{"fake":1},"stop",seat.model_id)
class LlmCallProvider:
    """Wraps experiments/nvidia/llm_call.py call() imported by path. No key handling here."""
    def __init__(self, llm_call_path, allow_paid=False, env=None, timeout=3500.0):
        spec=importlib.util.spec_from_file_location("omega_llm_call",llm_call_path)
        if spec is None or spec.loader is None: raise Refusal("LLM_CALL_LOAD",str(llm_call_path))
        self.mod=importlib.util.module_from_spec(spec); spec.loader.exec_module(self.mod)
        self.allow_paid=allow_paid; self.env=env; self.timeout=timeout
    def entry_for(self, model_id):
        hits=[r for r in self.mod.REGISTRY if r[1]==model_id or r[3]==model_id]
        # prefer exact registry-id match when model id is shared across providers
        exact=[r for r in hits if r[1]==model_id]
        if exact: hits=exact
        if not hits: raise ProviderFailure("unknown_model",f"{model_id} not in llm_call REGISTRY")
        return hits[0]
    def call(self, seat, prompt):
        entry=self.entry_for(seat.model_id)
        if entry[4]!="free" and not self.allow_paid:
            raise ProviderFailure("paid_refused",f"{entry[1]} is {entry[4]}; --allow-paid required")
        env=self.env
        if env is None: env=self.mod.load_env(self.mod.repo_root()/".env")
        try:
            text,usage,finish=self.mod.call(entry,prompt,"",0,"",env,self.timeout)
        except RuntimeError as e:
            msg=str(e)
            kind="empty_content" if "empty content" in msg else ("rate_limit" if "HTTP 429" in msg else "provider_error")
            raise ProviderFailure(kind,msg) from e
        if not text.strip(): raise ProviderFailure("empty_content",seat.model_id)
        return Reply(text,usage or {},finish,entry[1])
def _sha(b): return hashlib.sha256(b).hexdigest()
def assemble_prompts(seats, state=None, prompt_texts=None, harness_receipt=None, candidate_text=""):
    prompt_texts=prompt_texts or {}
    def base(name):
        if name in prompt_texts: return prompt_texts[name]
        seat=seats[name]
        if seat.prompt_file and Path(seat.prompt_file).is_file():
            return Path(seat.prompt_file).read_text(encoding="utf-8")
        return f"# {name} seat\n"
    ctor=base("constructor")
    if state is not None:
        ctor+=f"\n## Round {state.round_id} prompt\n{state.prompt}\n"
        if state.operons: ctor+="## Operons already checked\n" + "\n".join(f"- {o.id}: {o.text}" for o in state.operons)+"\n"
        if state.dead_ends: ctor+="## Dead ends (do not repeat)\n" + "\n".join(f"- {d.id}: {d.text}" for d in state.dead_ends)+"\n"
        for a in state.antibodies:
            if a.definition and a.definition in ctor:
                raise Refusal("ANTIBODY_LEAK",f"constructor prompt contains {a.id} definition text")
    opp=base("opposer")+"\n## Candidate\n"+candidate_text+"\n## Harness receipt\n"+json.dumps(harness_receipt or {},indent=2,sort_keys=True,default=str)+"\n"
    if state is not None and state.antibodies:
        opp+="## Antibodies (definitions)\n"+"\n".join(f"- {a.id}: {a.definition}" for a in state.antibodies[:5])+"\n"
    cons=base("consolidator")+"\n## Candidate\n"+candidate_text+"\n## Harness receipt\n"+json.dumps(harness_receipt or {},indent=2,sort_keys=True,default=str)
    cons+="\nWrite next_round.yaml with keys: round_id, prompt, operons, dead_ends, antibodies, portfolio, budget.\n"
    return {"constructor":ctor,"opposer":opp,"consolidator":cons}
REQUIRED_NEXT_KEYS=["round_id","prompt","operons","dead_ends","antibodies","portfolio","budget"]
def run_round(round_dir, seats, provider, crucible_path, state=None, prompt_texts=None,
              required_next_keys=None, harness_timeout=120):
    required_next_keys=required_next_keys or REQUIRED_NEXT_KEYS
    rd=Path(round_dir); rd.mkdir(parents=True,exist_ok=True)
    files={}; usage={}; models={}
    def save(name,text):
        b=text.encode("utf-8"); (rd/name).write_bytes(b); files[name]=_sha(b)
    prompts=assemble_prompts(seats,state,prompt_texts)
    ctor_reply=provider.call(seats["constructor"],prompts["constructor"])
    save("constructor_reply.md",ctor_reply.text); usage["constructor"]=ctor_reply.usage; models["constructor"]=ctor_reply.model_id or seats["constructor"].model_id
    # host harness: extract then run, via subprocess, timeout
    harness={"authority_effect":None}
    try:
        ex=subprocess.run([sys.executable,str(crucible_path),"extract",str(rd/"constructor_reply.md"),
                           "--outdir",str(rd/"candidates")],capture_output=True,text=True,timeout=harness_timeout)
        harness["extract_stdout"]=ex.stdout; harness["extract_returncode"]=ex.returncode
        try: extract=json.loads(ex.stdout)
        except Exception: extract={"status":"FAIL","written":[],"problems":["unparseable extract output"]}
        harness["extract"]=extract; runs=[]
        for cand in extract.get("written",[]):
            r=subprocess.run([sys.executable,str(crucible_path),"run",cand],
                             capture_output=True,text=True,timeout=harness_timeout)
            try: runs.append(json.loads(r.stdout))
            except Exception: runs.append({"verdict":"INCONCLUSIVE","candidate":cand,"detail":"unparseable"})
        harness["runs"]=runs
        verdicts=[r.get("verdict") for r in runs]
        harness["verdict"]=("FAIL" if "FAIL" in verdicts else
                            "PASS" if verdicts and all(v=="PASS" for v in verdicts) else "INCONCLUSIVE")
    except subprocess.TimeoutExpired:
        harness.update({"verdict":"INCONCLUSIVE","detail":"harness timeout"})
    save("harness_receipt.json",json.dumps(harness,indent=2,sort_keys=True,default=str))
    prompts=assemble_prompts(seats,state,prompt_texts,harness,ctor_reply.text)
    opp_reply=provider.call(seats["opposer"],prompts["opposer"])
    save("opposer_reply.md",opp_reply.text); usage["opposer"]=opp_reply.usage; models["opposer"]=opp_reply.model_id or seats["opposer"].model_id
    cons_reply=provider.call(seats["consolidator"],prompts["consolidator"])
    save("consolidator_reply.md",cons_reply.text); usage["consolidator"]=cons_reply.usage; models["consolidator"]=cons_reply.model_id or seats["consolidator"].model_id
    m=re.search(r"```(?:yaml|yml)\n(.*?)```",cons_reply.text,re.S)
    next_yaml=m.group(1) if m else cons_reply.text
    save("next_round.yaml",next_yaml)
    # host check: crucible check-yaml + required keys
    refusal=None
    try:
        chk=subprocess.run([sys.executable,str(crucible_path),"check-yaml",str(rd/"next_round.yaml"),
                            "--require",*required_next_keys],capture_output=True,text=True,timeout=harness_timeout)
        try: check=json.loads(chk.stdout)
        except Exception: check={"status":"FAIL","detail":"unparseable check-yaml output"}
        if check.get("status")!="PASS":
            refusal={"code":"NEXT_ROUND_YAML_REFUSED","detail":check.get("detail","")}
    except subprocess.TimeoutExpired:
        refusal={"code":"NEXT_ROUND_YAML_REFUSED","detail":"check-yaml timeout"}
    receipt={"authority_effect":None,"models":models,"usage":usage,"files":files,
             "harness_verdict":harness.get("verdict"),
             "terminal":"REFUSED" if refusal else "ROUND_COMPLETE","refusal":refusal}
    save("round_receipt.json",json.dumps(receipt,indent=2,sort_keys=True,default=str))
    receipt["files"]=files
    return receipt
