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
class ControlledProvider:
    """One host-controlled adapter for every provider, fake or live:
    same seat/prompt/reply validation on the offline and live paths.
    implemented != integrated != validated live: origin is recorded,
    research_status stays NOT_ESTABLISHED until a live run is checked."""
    def __init__(self,inner,execution_origin=None):
        self.inner=inner
        self.execution_origin=execution_origin or (
            "SYNTHETIC" if isinstance(inner,FakeProvider) else "LIVE")
        if self.execution_origin not in ("SYNTHETIC","LIVE","HOST"):
            raise Refusal("EXECUTION_ORIGIN",self.execution_origin)
        self.calls=[]
    def call(self,seat,prompt):
        if not getattr(seat,"name","") or not getattr(seat,"model_id",""):
            raise Refusal("SEAT_SHAPE","seat needs name+model_id")
        if not isinstance(prompt,str) or not prompt.strip():
            raise Refusal("PROMPT_SHAPE","prompt must be non-empty str")
        if len(prompt)>200000: raise Refusal("INPUT_TOO_LARGE","prompt")
        self.calls.append((seat.name,self.execution_origin))
        reply=self.inner.call(seat,prompt)
        if not isinstance(getattr(reply,"text",None),str) or not reply.text.strip():
            raise ProviderFailure("empty_content",seat.name)
        if not isinstance(getattr(reply,"usage",{}),dict):
            raise ProviderFailure("provider_error","usage must be mapping")
        return reply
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
    if not isinstance(provider,ControlledProvider):
        provider=ControlledProvider(provider)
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
             "execution_origin":provider.execution_origin,
             "mathematical_status":"NOT_ESTABLISHED",
             "replay_level":"NOT_REPLAYED","research_status":"NOT_ESTABLISHED",
             "integration_status":("offline_controlled_path" if
                 provider.execution_origin=="SYNTHETIC" else
                 "live_path_implemented_not_validated_by_this_receipt"),
             "terminal":"REFUSED" if refusal else "ROUND_COMPLETE","refusal":refusal}
    save("round_receipt.json",json.dumps(receipt,indent=2,sort_keys=True,default=str))
    receipt["files"]=files
    return receipt

# --- deterministic offline entry point: all stages, synthetic proposals ---
OFFLINE_LEDGER=("| Claim ID | Statement | Status |\n|---|---|---|\n"
                "| `OFFLINE-SYNTH-01` | synthetic identity fixture | `OPEN` |\n")
def run_offline_pipeline(round_dir, examples_dir=None):
    """Deterministic, offline, synthetic-labelled integration of every
    stage: state, stage graph, ingestion, opposition, consolidator,
    independent checking, controller, host budget, receipt, independent
    replay with checker reexecution, ablation, atlas. Proposals are exact
    claims/witnesses; no asserted verdict strings. No live model call;
    establishes plumbing only, no research/epistemic claim."""
    from .ablation import ArmConfig, ablation_run_binding, run_ablation
    from .archive import apply_antibodies, validate_mutagens, validate_portfolio
    from .atlas import atlas_card, bind_receipt, check_card
    from .consolidator import validate_consolidation
    from .controller import BudgetAccountant, call_with_retry, replay_receipts, run_loop
    from .errors import dump_yaml
    from .opposition import adjudicate
    from .roster import load_roster
    from .stage_graph import load_stage_graph
    from .state import load_state
    from .verifiers import RationalIdentityChecker
    rd=Path(round_dir); rd.mkdir(parents=True,exist_ok=True)
    examples=Path(examples_dir) if examples_dir else Path(__file__).parent/"examples"
    executed=[]; skipped=[]
    state=load_state(examples/"state.yaml"); executed.append("state_load")
    from .stage_graph import execute_stage_graph, load_stage_graph as _lsg
    _stages=_lsg(examples/"controller.yaml"); graph=[s.id for s in _stages]
    execute_stage_graph(_stages,{s.id:(lambda st: None) for s in _stages})
    executed.append("stage_graph_order_enforced")
    roster=load_roster(examples/"roster.yaml"); seats=roster.preset("default")
    executed.append("roster_preset_offline_validation")
    validate_portfolio(state.portfolio,{o.id for o in state.operons})
    validate_mutagens(state.mutagens)
    sanctuary=apply_antibodies([{"idea_id":"seed","entered_round":state.round_id}],
                               {"seed"},state.round_id+2)
    executed.append("archive_portfolio_mutagens_sanctuary")
    true_stmt="(x+1)**2 == x**2 + 2*x + 1"
    false_stmt="(x+1)**2 == x**2 + 1"
    proposal={"claim_id":"OFFLINE-SYNTH-01","synthetic":True,
              "claim":{"kind":"rational_identity","statement":true_stmt},
              "witness":{"kind":"rational_identity","statement":true_stmt}}
    provider=ControlledProvider(FakeProvider({"constructor":[json.dumps(proposal)],
        "opposer":["1. Keep. No defect in the synthetic fixture."],
        "consolidator":["synthetic next state follows"]}),
        execution_origin="SYNTHETIC")
    accountant=BudgetAccountant(40,0,0)
    seat_objs={n:Seat(n,seats[n].key if n in seats else "fake-model")
               for n in ("constructor","opposer","consolidator")}
    reply,_=call_with_retry(provider,seat_objs["constructor"],"synthetic proposal prompt",
                            accountant=accountant)
    ingested=json.loads(reply.text); executed.append("ingestion_synthetic_proposal")
    if ingested.get("synthetic") is not True:
        raise Refusal("OFFLINE_SYNTHETIC_LABEL","proposal must be labelled synthetic")
    opp=adjudicate(
        ["1. Reject. False variant is false.\n"
         "WITNESS: rational: CLAIM_ID: OFFLINE-SYNTH-01; (1+1)**2 != 1**2 + 1",
         "1. Keep. True variant stands."],
        None,intended_claim_id="OFFLINE-SYNTH-01",intended_statement=false_stmt)
    executed.append("opposition_valid_counterexample_classification")
    nxt=state.to_dict(); nxt["round_id"]=state.round_id+1
    nxt["budget"]["spent_calls"]=accountant.spent_calls
    validated=validate_consolidation(state,dump_yaml(nxt))
    executed.append("consolidator_validation")
    checker=RationalIdentityChecker()
    receipts=rd/"controller_receipts.jsonl"
    def runner(rnd):
        for seat_name in ("opposer","consolidator"):
            call_with_retry(provider,seat_objs[seat_name],"synthetic prompt",
                            accountant=accountant)
        return {"verification":{"claim_id":ingested["claim_id"],
                                "claim":ingested["claim"],"witness":ingested["witness"]},
                "new_checked_operons":1,"claim_ids":["OFFLINE-SYNTH-01"]}
    result=run_loop(runner,5,40,0,receipts_path=receipts,checker=checker,
                    accountant=accountant,
                    run_binding={"arm":"offline","seed":0,"run_id":"offline-main"})
    executed.append("independent_checking_controller_host_budget_receipt")
    replay=replay_receipts(receipts,checker=checker)
    executed.append("independent_replay_checker_reexecution")
    prompt_cfg={"template":"offline_synthetic_v1","synthetic":True}
    manifest_kw=dict(experiment_id="offline-synth-01",
        problem={"claim_id":"OFFLINE-SYNTH-01","statement":true_stmt},
        initial_state={"round_id":state.round_id},
        checker_config=checker.config,
        model_config={"models":["fake-model"]},
        prompt_template="offline_synthetic_v1",execution_origin="SYNTHETIC")
    arms=(ArmConfig("mono","monolithic",("fake-model",),"offline_crucible",(1,2,3),
                    budget_calls=10,prompt_config=prompt_cfg,crucible_version="synthetic-1",
                    checker_name=checker.name,checker_version=checker.version,**manifest_kw),
          ArmConfig("split","split",("fake-model",),"offline_crucible",(1,2,3),
                    budget_calls=10,prompt_config=prompt_cfg,crucible_version="synthetic-1",
                    checker_name=checker.name,checker_version=checker.version,**manifest_kw))
    def ablation_runner(arm,seed):
        acc=BudgetAccountant(10,0,0); acc.reserve(3,0,label=f"ablation:{arm.name}:{seed}")
        stmt=true_stmt if arm.kind=="split" else false_stmt
        path=rd/f"ablation_{arm.name}_{seed}.jsonl"
        run_loop(lambda rnd:{"verification":{"claim_id":"OFFLINE-SYNTH-01",
                    "claim":{"kind":"rational_identity","statement":stmt},
                    "witness":{"kind":"rational_identity","statement":stmt}},
                    "new_checked_operons":1,"diagnostic":arm.kind=="monolithic"},
                 5,10,0,receipts_path=path,checker=checker,accountant=acc,
                 run_binding=ablation_run_binding(arm,seed,f"offline-{arm.name}-{seed}"),
                 execution_origin="SYNTHETIC")
        return path
    ablation=run_ablation(arms[0],arms[1],ablation_runner,checker=checker)
    executed.append("ablation_paired_bound_receipts")
    bound_receipt={"round_id":state.round_id,"terminal":result["terminal"],
        "claim_bindings":[{"claim_id":"OFFLINE-SYNTH-01","claim":ingested["claim"],
            "witness":dict(ingested["witness"],claim_id="OFFLINE-SYNTH-01"),
            "outcome":result["outcome"],"verdict":"PASS",
            "execution_origin":"SYNTHETIC",
            "verification_level":replay["verification_level"]}]}
    binding=bind_receipt(bound_receipt,OFFLINE_LEDGER)
    card=atlas_card(binding); check_card(card,OFFLINE_LEDGER,bound_receipt)
    (rd/"atlas_card.md").write_text(card,encoding="utf-8")
    executed.append("atlas_binding")
    skipped.append("live_model_calls: NOT_RUN (offline synthetic only)")
    skipped.append("lean_replay: NOT_RUN in offline pipeline (separate checker tests)")
    receipt={"authority_effect":None,"synthetic":True,
        "execution_origin":"SYNTHETIC","research_status":"NOT_ESTABLISHED",
        "mathematical_status":result["mathematical_status"],
        "outcome":result["outcome"],
        "stages_executed":executed,"stages_skipped":skipped,
        "stage_graph_order":graph,"terminal":result["terminal"],
        "replay_level":replay["verification_level"],
        "opposition_rejection_classes":opp["rejection_classes"],
        "opposition_terminal":opp["terminal"],
        "next_round_id":validated.round_id,"sanctuary":sanctuary,
        "budget":accountant.snapshot(),
        "ablation":{k:{"counts":v["counts"],"incomplete":v["incomplete"]}
                    for k,v in ablation["table"].items()},
        "atlas":{"terminal_source":binding["terminal_source"],
                 "ledger_revision":binding["ledger_revision"],
                 "claim_bindings":binding["claim_bindings"]},
        "does_not_establish":"any research, immune-separation, new-math or "
                             "epistemic-correctness claim; synthetic plumbing only"}
    (rd/"offline_receipt.json").write_text(
        json.dumps(receipt,indent=2,sort_keys=True,default=str),encoding="utf-8")
    return receipt
