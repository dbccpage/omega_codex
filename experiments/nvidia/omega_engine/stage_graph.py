"""Stage 2: stage graph from YAML. AuthorityEffect: None.
holds_on: stage file shaped like omega_engine_pfp controller.yaml (stages list,
executor model|host, requires). Diverges deliberately: a seat/model on a host
stage is refused here even though upstream controller.yaml carries seat fields
on host stages 5 and 8; host stages are code.
Does not establish: that any stage handler/seat exists at run time.
"""
from __future__ import annotations
from dataclasses import dataclass
from pathlib import Path
from .errors import Refusal, load_yaml_text, require_str, check_keys, require_list
@dataclass
class Stage:
    id:str; executor:str; requires:list; seat:str|None=None; handler:str|None=None; name:str=""
def parse_stage_graph(d):
    if not isinstance(d,dict) or "stages" not in d:
        raise Refusal("STAGE_GRAPH_SHAPE","top-level mapping with stages list required")
    raw=require_list(d["stages"],"stages")
    if not raw: raise Refusal("STAGE_GRAPH_SHAPE","stages must be non-empty list")
    extra=set(d)-{"stages"}
    if extra: raise Refusal("UNKNOWN_KEY",f"stage graph: unknown keys {sorted(map(str,extra))}")
    stages=[]; seen=set()
    for i,s in enumerate(raw):
        check_keys(s,{"id","stage","name","executor","requires","seat","handler","model"},f"stages[{i}]")
        sid=s.get("id",s.get("stage"))
        if type(sid) is int: sid=str(sid)
        require_str(sid,"stage id",nonempty=True)
        if sid in seen: raise Refusal("DUPLICATE_STAGE",sid)
        seen.add(sid)
        ex=s.get("executor")
        if ex not in ("model","host"): raise Refusal("BAD_EXECUTOR",f"{sid}: executor {ex!r}")
        req=require_list(s.get("requires",[]),f"{sid}.requires")
        req=[str(r) if type(r) is int else require_str(r,"requires entry",nonempty=True) for r in req]
        if len(req)!=len(set(req)): raise Refusal("DUPLICATE_DEPENDENCY",sid)
        seat=s.get("seat"); model=s.get("model"); handler=s.get("handler")
        if ex=="host":
            if seat is not None or model is not None:
                raise Refusal("MODEL_ON_HOST_STAGE",f"{sid}: host stage cannot carry seat/model")
            require_str(handler,f"{sid}.handler",nonempty=True)
        else:
            require_str(seat,f"{sid}.seat",nonempty=True)
            if handler is not None: raise Refusal("HANDLER_ON_MODEL_STAGE",sid)
        name=s.get("name","")
        if name is None: name=""
        require_str(name,"stage name")
        stages.append(Stage(sid,ex,req,seat,handler,name))
    ids={s.id for s in stages}
    for s in stages:
        for r in s.requires:
            if r not in ids: raise Refusal("MISSING_DEPENDENCY",f"{s.id} requires missing {r}")
            if r==s.id: raise Refusal("STAGE_CYCLE",f"{s.id} requires itself")
    return stages
def topo_order(stages):
    done=[]; done_ids=set(); remaining=list(stages)
    while remaining:
        ready=[s for s in remaining if all(r in done_ids for r in s.requires)]
        if not ready: raise Refusal("STAGE_CYCLE","dependency cycle among "+",".join(s.id for s in remaining))
        nxt=ready[0]  # stable by file order among ready
        done.append(nxt); done_ids.add(nxt.id); remaining.remove(nxt)
    return done
def load_stage_graph_text(text): return topo_order(parse_stage_graph(load_yaml_text(text,"STAGE_YAML_PARSE")))
def load_stage_graph(path): return load_stage_graph_text(Path(path).read_text(encoding="utf-8"))

def execute_stage_graph(stages, handlers):
    """Execute in topo order; a stage runs only after its requires have
    completed, and every stage must have a host handler. Returns the
    executed order. Ordering is enforced in execution, not just parsed."""
    ordered=topo_order(stages); done=[]
    for st in ordered:
        missing=[r for r in st.requires if r not in done]
        if missing:
            raise Refusal("STAGE_ORDER",f"{st.id} before requires {missing}")
        h=handlers.get(st.id)
        if h is None: raise Refusal("STAGE_HANDLER",f"no handler for stage {st.id}")
        h(st); done.append(st.id)
    return done
