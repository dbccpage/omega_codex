"""Stage 1: state.yaml schema, loader, writer. AuthorityEffect: None.
holds_on: PyYAML safe_load; exact int budget fields (bool refused); antibody
definitions are text, never bare IDs; every AB-number reference resolves to a definition.
Does not establish: that operons/antibodies are true, only that the record is well-formed.
"""
from __future__ import annotations
import re
from dataclasses import dataclass, field, asdict
from pathlib import Path
from .errors import Refusal, load_yaml_text, dump_yaml, require_int, require_str, check_keys
AB_REF=re.compile(r"\bAB\d+\b")
PORTFOLIO_KINDS=("alien_wildcard","coupler","boundary_anchor")
TOP={"round_id","prompt","operons","dead_ends","antibodies","portfolio","budget","mutagens","sanctuary","stage_antibodies"}
@dataclass
class Operon: id:str; text:str; source:str=""
@dataclass
class DeadEnd: id:str; text:str; reason:str=""
@dataclass
class Antibody: id:str; definition:str
@dataclass
class Budget: max_calls:int; max_cost_units:int; spent_calls:int=0; spent_cost_units:int=0
@dataclass
class SanctuaryEntry: idea_id:str; entered_round:int; text:str=""
@dataclass
class RoundState:
    round_id:int; prompt:str
    operons:list=field(default_factory=list); dead_ends:list=field(default_factory=list)
    antibodies:list=field(default_factory=list)
    portfolio:dict=field(default_factory=lambda:{k:None for k in PORTFOLIO_KINDS})
    budget:Budget=field(default_factory=lambda:Budget(0,0))
    mutagens:list=field(default_factory=list); sanctuary:list=field(default_factory=list)
    stage_antibodies:dict=field(default_factory=dict)
    def to_dict(self): return asdict(self)

def _items(v, where):
    if not isinstance(v,list): raise Refusal("TYPE_ERROR",f"{where} must be a list")
    return v
def validate_state_dict(d):
    check_keys(d,TOP,"state")
    for k in ("round_id","prompt","budget"):
        if k not in d: raise Refusal("MISSING_KEY",f"state missing {k}")
    require_int(d["round_id"],"round_id"); require_str(d["prompt"],"prompt")
    if d["round_id"]<0: raise Refusal("RANGE_ERROR","round_id < 0")
    antibodies=[]
    for a in _items(d.get("antibodies",[]),"antibodies"):
        check_keys(a,{"id","definition"},"antibody")
        require_str(a.get("id"),"antibody.id",nonempty=True)
        require_str(a.get("definition"),"antibody.definition",nonempty=True)
        if AB_REF.fullmatch(a["definition"].strip()):
            raise Refusal("BARE_ANTIBODY_DEFINITION",f"{a['id']} definition is a bare ID")
        antibodies.append(Antibody(a["id"],a["definition"]))
    def dup(ids,where):
        if len(ids)!=len(set(ids)): raise Refusal("DUPLICATE_ID",f"duplicate id in {where}")
    dup([a.id for a in antibodies],"antibodies")
    operons=[]
    for o in _items(d.get("operons",[]),"operons"):
        check_keys(o,{"id","text","source"},"operon")
        operons.append(Operon(require_str(o.get("id"),"operon.id",nonempty=True),
                              require_str(o.get("text"),"operon.text",nonempty=True),
                              require_str(o.get("source",""),"operon.source")))
    dup([o.id for o in operons],"operons")
    dead=[]
    for o in _items(d.get("dead_ends",[]),"dead_ends"):
        check_keys(o,{"id","text","reason"},"dead_end")
        dead.append(DeadEnd(require_str(o.get("id"),"dead_end.id",nonempty=True),
                            require_str(o.get("text"),"dead_end.text",nonempty=True),
                            require_str(o.get("reason",""),"dead_end.reason")))
    dup([o.id for o in dead],"dead_ends")
    portfolio=d.get("portfolio",{k:None for k in PORTFOLIO_KINDS})
    check_keys(portfolio,set(PORTFOLIO_KINDS),"portfolio")
    portfolio={k:portfolio.get(k) for k in PORTFOLIO_KINDS}
    op_ids={o.id for o in operons}; seen=set()
    for k,v in portfolio.items():
        if v is not None:
            require_str(v,f"portfolio.{k}",nonempty=True)
            if v not in op_ids: raise Refusal("PORTFOLIO_UNKNOWN_OPERON",f"{k} -> {v}")
            if v in seen: raise Refusal("PORTFOLIO_DUPLICATE",f"{v} in two slots")
            seen.add(v)
    b=d["budget"]; check_keys(b,{"max_calls","max_cost_units","spent_calls","spent_cost_units"},"budget")
    budget=Budget(require_int(b.get("max_calls"),"budget.max_calls"),
                  require_int(b.get("max_cost_units"),"budget.max_cost_units"),
                  require_int(b.get("spent_calls",0),"budget.spent_calls"),
                  require_int(b.get("spent_cost_units",0),"budget.spent_cost_units"))
    if min(budget.max_calls,budget.max_cost_units,budget.spent_calls,budget.spent_cost_units)<0:
        raise Refusal("RANGE_ERROR","budget values must be >= 0")
    if budget.spent_calls>budget.max_calls or budget.spent_cost_units>budget.max_cost_units:
        raise Refusal("BUDGET_EXCEEDED","spent exceeds max")
    mutagens=[require_str(m,"mutagen",nonempty=True) for m in _items(d.get("mutagens",[]),"mutagens")]
    sanctuary=[]
    for s in _items(d.get("sanctuary",[]),"sanctuary"):
        check_keys(s,{"idea_id","entered_round","text"},"sanctuary")
        sanctuary.append(SanctuaryEntry(require_str(s.get("idea_id"),"idea_id",nonempty=True),
                                        require_int(s.get("entered_round"),"entered_round"),
                                        require_str(s.get("text",""),"sanctuary.text")))
    dup([s.idea_id for s in sanctuary],"sanctuary")
    sa=d.get("stage_antibodies",{})
    if not isinstance(sa,dict): raise Refusal("TYPE_ERROR","stage_antibodies must be mapping")
    stage_antibodies={}
    for stage,ids in sa.items():
        require_str(stage,"stage name",nonempty=True)
        stage_antibodies[stage]=[require_str(i,"stage antibody id",nonempty=True) for i in _items(ids,"stage_antibodies")]
    # bare AB reference scan over every text field
    defined={a.id for a in antibodies}
    texts=[d["prompt"]]+[o.text for o in operons]+[o.source for o in operons]\
          +[o.text for o in dead]+[o.reason for o in dead]\
          +[a.definition for a in antibodies]+mutagens+[s.text for s in sanctuary]
    for t in texts:
        for ref in AB_REF.findall(t):
            if ref not in defined:
                raise Refusal("BARE_AB_REFERENCE",f"{ref} referenced without a definition")
    for stage,ids in stage_antibodies.items():
        for i in ids:
            if i not in defined: raise Refusal("BARE_AB_REFERENCE",f"stage {stage} inlines undefined {i}")
    return RoundState(d["round_id"],d["prompt"],operons,dead,antibodies,portfolio,budget,mutagens,sanctuary,stage_antibodies)
def is_well_formed(d):
    try: validate_state_dict(d); return True
    except Refusal: return False
def load_state_text(text):
    d=load_yaml_text(text,"STATE_YAML_PARSE")
    if d is None: raise Refusal("STATE_EMPTY","state document is empty")
    return validate_state_dict(d)
def load_state(path): return load_state_text(Path(path).read_text(encoding="utf-8"))
def dump_state(state): 
    validate_state_dict(state.to_dict()); return dump_yaml(state.to_dict())
def write_state(state,path): Path(path).write_text(dump_state(state),encoding="utf-8")
