"""Stage 9: ablation of the engine itself. AuthorityEffect: None.
holds_on: both arms name the identical model set and crucible, >=3 seeds per
arm, scoring is host-checked terminal counts only (fixed external scoring).
Does not establish: immune-separation in general; counts are under these
prompts/models/budget/seeds only. No live run is performed by this module.
"""
from __future__ import annotations
from dataclasses import dataclass
from .errors import Refusal, require_str
from .gate import TERMINALS
FENCE=("Counts under these prompts/models/budget/seeds only; "
       "does not establish immune-separation in general.")
@dataclass
class ArmConfig:
    name:str; kind:str; models:tuple; crucible:str; seeds:tuple
def run_ablation(monolithic, split, runner):
    for arm in (monolithic,split):
        require_str(arm.name,"arm name",nonempty=True)
        if len(arm.seeds)<3: raise Refusal("ABLATION_SEEDS",f"{arm.name}: need >=3 seeds")
        if len(set(arm.seeds))!=len(arm.seeds): raise Refusal("ABLATION_SEEDS","duplicate seeds")
    if monolithic.kind!="monolithic" or split.kind!="split":
        raise Refusal("ABLATION_ARMS","arms must be monolithic vs split")
    if set(monolithic.models)!=set(split.models):
        raise Refusal("ABLATION_MODELS","arms must name identical model set")
    if monolithic.crucible!=split.crucible:
        raise Refusal("ABLATION_CRUCIBLE","arms must share the crucible")
    table={}
    for arm in (monolithic,split):
        counts={t:0 for t in TERMINALS}
        for seed in arm.seeds:
            terminal=runner(arm,seed)
            if terminal not in TERMINALS: raise Refusal("ABLATION_TERMINAL",str(terminal))
            counts[terminal]+=1
        table[arm.name]={"kind":arm.kind,"seeds":list(arm.seeds),"counts":counts}
    lines=["| Arm | Kind | Seeds | "+" | ".join(TERMINALS)+" |",
           "|---|---|---:|"+"---:|"*len(TERMINALS)]
    for name,row in table.items():
        lines.append(f"| {name} | {row['kind']} | {len(row['seeds'])} | "+
                     " | ".join(str(row['counts'][t]) for t in TERMINALS)+" |")
    lines.append(""); lines.append(FENCE); lines.append("AuthorityEffect: None.")
    return {"table":table,"markdown":"\n".join(lines),"fence":FENCE,"authority_effect":None}
