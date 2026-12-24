"""Stage 9: ablation of the engine itself. AuthorityEffect: None.
holds_on: paired identical seed sets, identical model set, crucible and
crucible/checker versions, identical call/cost/token budgets, prompt
config recorded by canonical hash. Each counted receipt is bound to
arm+seed+config_hash+unique run_id; duplicate run ids and receipt reuse
(content-identical) are refused. VERIFIED/OPEN_OBSTRUCTION count only at
CHECKER_REEXECUTED level; synthetic, receipt-asserted/transition-only and
incomplete runs are reported separately, never folded into verified
counts. A bare terminal string is refused.
Does not establish: immune-separation in general, or any epistemic claim;
counts are under these prompts/models/budget/seeds only. No live run.
"""
from __future__ import annotations
import hashlib
from dataclasses import dataclass, field
from pathlib import Path
from .controller import replay_receipts
from .errors import Refusal, require_int, require_str
from .gate import TERMINALS
from .verifiers import canonical, canonical_json
FENCE=("Counts under these prompts/models/budget/seeds only; "
       "does not establish immune-separation in general.")
def _hash(obj):
    return hashlib.sha256(canonical_json(canonical(obj)).encode()).hexdigest()
@dataclass(frozen=True)
class ArmConfig:
    """Immutable arm declaration. The manifest (below) is what a run
    receipt must match exactly: declared config != executed config
    invalidates the run. Arms must declare the same experiment/problem/
    initial state; only kind (the treatment) and prompt may differ."""
    name:str; kind:str; models:tuple; crucible:str; seeds:tuple
    budget_calls:int=10; budget_cost_units:int=0; budget_token_units:int=0
    prompt_config:dict=field(default_factory=dict)
    crucible_version:str=""; checker_name:str=""; checker_version:str=""
    experiment_id:str=""; problem:dict=field(default_factory=dict)
    initial_state:dict=field(default_factory=dict)
    checker_config:dict=field(default_factory=dict)
    model_config:dict=field(default_factory=dict)
    prompt_template:str=""; execution_origin:str="SYNTHETIC"
    def config_dict(self):
        return {"arm":self.name,"kind":self.kind,"models":list(self.models),
                "crucible":self.crucible,"crucible_version":self.crucible_version,
                "checker_name":self.checker_name,"checker_version":self.checker_version,
                "budget_calls":self.budget_calls,"budget_cost_units":self.budget_cost_units,
                "budget_token_units":self.budget_token_units,
                "prompt_config":canonical(self.prompt_config)}
    @property
    def config_hash(self): return _hash(self.config_dict())
    def manifest(self,seed):
        return {"experiment_id":self.experiment_id,
            "problem_hash":_hash(self.problem),
            "initial_state_hash":_hash(self.initial_state),
            "checker_config_hash":_hash(self.checker_config),
            "model_config_hash":_hash(self.model_config or
                                      {"models":list(self.models)}),
            "prompt_template_hash":_hash({"template":self.prompt_template,
                                          "prompt_config":self.prompt_config}),
            "seed":seed,"budget_calls":self.budget_calls,
            "budget_cost_units":self.budget_cost_units,
            "budget_token_units":self.budget_token_units,
            "execution_origin":self.execution_origin,
            "arm":self.name,"kind":self.kind,
            "checker_name":self.checker_name,
            "checker_version":self.checker_version,
            "research_status":"NOT_ESTABLISHED","authority_effect":None}
    def manifest_hash(self,seed): return _hash(self.manifest(seed))
def ablation_run_binding(arm,seed,run_id):
    return {"arm":arm.name,"kind":arm.kind,"seed":seed,"run_id":run_id,
            "config_hash":arm.config_hash,"config":arm.config_dict(),
            "manifest":arm.manifest(seed),
            "manifest_hash":arm.manifest_hash(seed)}
def run_ablation(monolithic, split, runner, checker=None):
    for arm in (monolithic,split):
        require_str(arm.name,"arm name",nonempty=True)
        require_str(arm.crucible,"crucible",nonempty=True)
        if len(arm.seeds)<3: raise Refusal("ABLATION_SEEDS",f"{arm.name}: need >=3 seeds")
        if len(set(arm.seeds))!=len(arm.seeds): raise Refusal("ABLATION_SEEDS","duplicate seeds")
        for n in ("budget_calls","budget_cost_units","budget_token_units"):
            require_int(getattr(arm,n),n)
            if getattr(arm,n)<0: raise Refusal("ABLATION_BUDGET",n)
        if not isinstance(arm.prompt_config,dict) or not arm.prompt_config:
            raise Refusal("ABLATION_PROMPT_CONFIG",f"{arm.name}: prompt_config must be recorded")
        canonical(arm.prompt_config)
        require_str(arm.experiment_id,"experiment_id",nonempty=True)
        if not isinstance(arm.problem,dict) or not arm.problem:
            raise Refusal("ABLATION_PROBLEM",f"{arm.name}: problem must be declared")
        if not isinstance(arm.initial_state,dict) or not arm.initial_state:
            raise Refusal("ABLATION_PROBLEM",f"{arm.name}: initial_state must be declared")
        canonical(arm.problem); canonical(arm.initial_state)
        canonical(arm.checker_config); canonical(arm.model_config)
        if arm.execution_origin not in ("SYNTHETIC","LIVE","HOST"):
            raise Refusal("EXECUTION_ORIGIN",arm.execution_origin)
    if monolithic.name==split.name:
        raise Refusal("ABLATION_ARMS",f"duplicate arm name {monolithic.name!r} would overwrite results")
    if monolithic.experiment_id!=split.experiment_id:
        raise Refusal("ABLATION_PROBLEM","arms must share experiment_id")
    if canonical(monolithic.problem)!=canonical(split.problem):
        raise Refusal("ABLATION_PROBLEM",
            "arms must declare equivalent problems; different initial "
            "problems are not an ablation")
    if canonical(monolithic.initial_state)!=canonical(split.initial_state):
        raise Refusal("ABLATION_PROBLEM","arms must share initial_state")
    if canonical(monolithic.checker_config)!=canonical(split.checker_config):
        raise Refusal("ABLATION_CHECKER","arms must share checker_config")
    if monolithic.execution_origin!=split.execution_origin:
        raise Refusal("ABLATION_PROBLEM","arms must share execution_origin")
    if monolithic.kind!="monolithic" or split.kind!="split":
        raise Refusal("ABLATION_ARMS","arms must be monolithic vs split")
    if set(monolithic.seeds)!=set(split.seeds):
        raise Refusal("ABLATION_SEEDS","paired ablation requires identical seed sets")
    if set(monolithic.models)!=set(split.models):
        raise Refusal("ABLATION_MODELS","arms must name identical model set")
    if monolithic.crucible!=split.crucible or monolithic.crucible_version!=split.crucible_version:
        raise Refusal("ABLATION_CRUCIBLE","arms must share crucible+version")
    if (monolithic.checker_name,monolithic.checker_version)!=(split.checker_name,split.checker_version):
        raise Refusal("ABLATION_CHECKER","arms must share checker identity/version")
    if checker is not None and monolithic.checker_name and \
            (checker.name,checker.version)!=(monolithic.checker_name,monolithic.checker_version):
        raise Refusal("ABLATION_CHECKER","host checker disagrees with arm config")
    for n in ("budget_calls","budget_cost_units","budget_token_units"):
        if getattr(monolithic,n)!=getattr(split,n):
            raise Refusal("ABLATION_BUDGET",f"arms must have identical {n}")
    table={}; seen_run_ids=set(); seen_receipt_hashes=set()
    for arm in (monolithic,split):
        counts={t:0 for t in TERMINALS}; unverified={t:0 for t in TERMINALS}
        synthetic=0; incomplete=[]; runs=[]
        for seed in arm.seeds:
            out=runner(arm,seed)
            if out is None or (isinstance(out,dict) and out.get("incomplete")):
                reason=(out or {}).get("incomplete","runner returned no receipt")
                incomplete.append({"seed":seed,"reason":str(reason)})
                runs.append({"seed":seed,"level":"INCOMPLETE","terminal":None})
                continue
            claimed=None
            if isinstance(out,dict):
                claimed=out.get("terminal"); receipts=out.get("receipts_path")
            else:
                receipts=out
            if not isinstance(receipts,(str,Path)) or not Path(receipts).is_file():
                raise Refusal("ABLATION_TERMINAL_UNAUTHENTICATED",
                              f"{arm.name} seed {seed}: runner must return a controller "
                              f"receipts path, got {out!r}")
            content_hash=hashlib.sha256(Path(receipts).read_bytes()).hexdigest()
            if content_hash in seen_receipt_hashes:
                raise Refusal("ABLATION_RECEIPT_REUSE",
                              f"{arm.name} seed {seed}: receipt content reused across runs")
            seen_receipt_hashes.add(content_hash)
            replay=replay_receipts(receipts,checker=checker)
            terminal=replay["terminal"]; level=replay["verification_level"]
            binding=replay.get("run_binding") or {}
            if binding.get("arm")!=arm.name or binding.get("seed")!=seed \
                    or binding.get("config_hash")!=arm.config_hash \
                    or binding.get("manifest_hash")!=arm.manifest_hash(seed) \
                    or canonical(binding.get("manifest") or {})!=canonical(arm.manifest(seed)):
                raise Refusal("ABLATION_BINDING_MISMATCH",
                    f"{arm.name} seed {seed}: receipt manifest != declared manifest")
            hdr=replay["header"]
            hdr_checker=hdr.get("checker") or {}
            if hdr.get("execution_origin","SYNTHETIC")!=arm.execution_origin \
                    or hdr.get("budget_calls")!=arm.budget_calls \
                    or hdr.get("budget_cost_units")!=arm.budget_cost_units \
                    or hdr.get("budget_token_units",0)!=arm.budget_token_units \
                    or (arm.checker_name and hdr_checker.get("name")!=arm.checker_name) \
                    or (arm.checker_config and canonical(hdr_checker.get("config") or {})
                        !=canonical(arm.checker_config)):
                raise Refusal("ABLATION_BINDING_MISMATCH",
                    f"{arm.name} seed {seed}: executed header config != declared manifest")
            run_id=binding.get("run_id")
            if not run_id: raise Refusal("ABLATION_BINDING_MISMATCH","receipt has no run_id")
            if run_id in seen_run_ids:
                raise Refusal("ABLATION_DUPLICATE_RUN_ID",str(run_id))
            seen_run_ids.add(run_id)
            if terminal not in TERMINALS: raise Refusal("ABLATION_TERMINAL",str(terminal))
            if claimed is not None and claimed!=terminal:
                raise Refusal("ABLATION_TERMINAL_MISMATCH",
                              f"{arm.name} seed {seed}: claimed {claimed!r}, replayed {terminal!r}")
            header_checker=(replay["header"].get("checker") or {})
            if header_checker.get("synthetic"):
                synthetic+=1; unverified[terminal]+=1
                runs.append({"seed":seed,"run_id":run_id,"level":"SYNTHETIC_PLUMBING",
                             "terminal":terminal})
            elif terminal in ("VERIFIED","OPEN_OBSTRUCTION") and level!="CHECKER_REEXECUTED":
                unverified[terminal]+=1
                incomplete.append({"seed":seed,"reason":
                    f"{terminal} at {level}, not CHECKER_REEXECUTED; not counted"})
                runs.append({"seed":seed,"run_id":run_id,"level":level,"terminal":terminal})
            else:
                counts[terminal]+=1
                runs.append({"seed":seed,"run_id":run_id,"level":level,"terminal":terminal})
        table[arm.name]={"kind":arm.kind,"seeds":list(arm.seeds),"counts":counts,
            "unverified_counts":unverified,"synthetic_runs":synthetic,
            "incomplete":incomplete,"runs":runs,"config_hash":arm.config_hash,
            "execution_origin":arm.execution_origin,
            "research_status":"NOT_ESTABLISHED",
            "empirical_claim":False if arm.execution_origin=="SYNTHETIC" else None,
            "manifest_hashes":{str(sd):arm.manifest_hash(sd) for sd in arm.seeds},
            "budget":{"calls":arm.budget_calls,"cost_units":arm.budget_cost_units,
                      "token_units":arm.budget_token_units,
                      "cost_unit_kind":"accounting_units_not_currency"}}
    lines=["| Arm | Kind | Seeds | "+" | ".join(TERMINALS)+" | Unverified | Incomplete |",
           "|---|---|---:|"+"---:|"*len(TERMINALS)+"---:|---:|"]
    for name,row in table.items():
        lines.append(f"| {name} | {row['kind']} | {len(row['seeds'])} | "+
                     " | ".join(str(row['counts'][t]) for t in TERMINALS)+
                     f" | {sum(row['unverified_counts'].values())} | {len(row['incomplete'])} |")
    lines.append(""); lines.append(FENCE); lines.append("AuthorityEffect: None.")
    return {"table":table,"markdown":"\n".join(lines),"fence":FENCE,
            "execution_origin":monolithic.execution_origin,
            "research_status":"NOT_ESTABLISHED",
            "empirical_claim":False if monolithic.execution_origin=="SYNTHETIC" else None,
            "authority_effect":None}
