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
@dataclass
class ArmConfig:
    name:str; kind:str; models:tuple; crucible:str; seeds:tuple
    budget_calls:int=10; budget_cost_units:int=0; budget_token_units:int=0
    prompt_config:dict=field(default_factory=dict)
    crucible_version:str=""; checker_name:str=""; checker_version:str=""
    def config_dict(self):
        return {"arm":self.name,"kind":self.kind,"models":list(self.models),
                "crucible":self.crucible,"crucible_version":self.crucible_version,
                "checker_name":self.checker_name,"checker_version":self.checker_version,
                "budget_calls":self.budget_calls,"budget_cost_units":self.budget_cost_units,
                "budget_token_units":self.budget_token_units,
                "prompt_config":canonical(self.prompt_config)}
    @property
    def config_hash(self):
        return hashlib.sha256(canonical_json(self.config_dict()).encode()).hexdigest()
def ablation_run_binding(arm,seed,run_id):
    return {"arm":arm.name,"kind":arm.kind,"seed":seed,"run_id":run_id,
            "config_hash":arm.config_hash,"config":arm.config_dict()}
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
    if monolithic.name==split.name:
        raise Refusal("ABLATION_ARMS",f"duplicate arm name {monolithic.name!r} would overwrite results")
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
                    or binding.get("config_hash")!=arm.config_hash:
                raise Refusal("ABLATION_BINDING_MISMATCH",
                    f"{arm.name} seed {seed}: receipt binding {binding!r} != arm/seed/config")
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
    return {"table":table,"markdown":"\n".join(lines),"fence":FENCE,"authority_effect":None}
