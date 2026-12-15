from __future__ import annotations
from dataclasses import dataclass, field
from typing import List, Dict, Any, Tuple, Optional, Sequence
import time, random, math
import sovereign_code_auditor_v3 as sca
from evo.metrics import Fitness, multiset_findings, pareto_front
from evo.ops.nat_pipelines import to_functor_pipeline
from evo.kill_switch import KillSwitch, KillSwitchConfig
from evo.laws.uros import UROSHooks, classify_finding, summarize_levels
try:
    from evo.laws import categorical as law_cat
except Exception:
    law_cat=None

@dataclass
class Candidate:
    transforms: List[object] = field(default_factory=list)
    pre_emit_functor: bool = False
    thresholds: Optional[sca.Thresholds] = None
    notes: Dict[str, Any] = field(default_factory=dict)

@dataclass
class EvalResult:
    fitness: Fitness
    law_results: Dict[str, Any]
    findings_dist: Dict[str,int]
    elapsed_s: float

def evaluate(candidate: Candidate, sources: Sequence[Tuple[str,str]], root_dir: Optional[str]=None) -> EvalResult:
    t0=time.time()
    auditor=sca.SovereignCodeAuditor(transforms=candidate.transforms)
    if candidate.pre_emit_functor and hasattr(auditor.functor, "transform_functor"):
        pipe=to_functor_pipeline(candidate.transforms)
        if pipe is not None: auditor.functor = auditor.functor.transform_functor(pipe)
    all_findings=[]
    for fp, src in sources:
        r = auditor.audit_source(src, filepath=fp)
        all_findings.extend(r.findings)
    laws={}
    if law_cat is not None and sources:
        s=sources[0][1]
        try:
            laws["assoc_identity"]=bool(law_cat.law_associativity_identity(s))
            laws["functor_comp"]=bool(law_cat.law_functor_composition(s))
            laws["naturality"]=bool(law_cat.law_naturality_post_vs_pre(s))
        except Exception:
            pass
    # UROS classification
    hooks=candidate.notes.get("uros_hooks") if candidate.notes else None
    if hooks is None:
        hooks=UROSHooks(is_recognized=lambda k: False, triage_label=lambda f: None, has_sovereign_rule=lambda k: False)
    levels=[classify_finding(f, hooks) for f in all_findings]
    laws["uros_counts"]=summarize_levels(levels)
    # Dist
    dist={}
    for f in all_findings: dist[f.rule]=dist.get(f.rule,0)+1
    law_passes=[v for v in laws.values() if isinstance(v,bool)]
    law_score=(sum(1 for v in law_passes if v)/max(1,len(law_passes))) if law_passes else 1.0
    quality_score=0.5+0.5*math.tanh(len(all_findings)/200.0)
    stability=1.0
    if hasattr(sca.DetectorFunctor, "transform_functor") and sources:
        P=sca.SovereignCodeAuditor(transforms=candidate.transforms).audit_source(sources[0][1])
        F=sca.SovereignCodeAuditor(transforms=[])
        pipe=to_functor_pipeline(candidate.transforms)
        if pipe is not None:
            F.functor=F.functor.transform_functor(pipe)
            rF=F.audit_source(sources[0][1])
            msP=multiset_findings(P.findings); msF=multiset_findings(rF.findings)
            inter=sum((msP & msF).values()); union=sum((msP | msF).values()) or 1
            stability=inter/union
    elapsed=time.time()-t0
    speed_score=1.0/(1.0+elapsed)
    novelty=0.5
    fit=Fitness(law_score=law_score, quality_score=quality_score, stability=stability, speed_score=speed_score, novelty=novelty)
    return EvalResult(fitness=fit, law_results=laws, findings_dist=dist, elapsed_s=elapsed)

@dataclass
class EvoConfig:
    generations: int = 10
    population: int = 6
    keep_top: int = 3
    mutation_rate: float = 0.7
    use_pre_emit_functor: bool = True
    log_dir: str = "runs"

def evolve(initial: List[Candidate], sources: Sequence[Tuple[str,str]], cfg: EvoConfig, root_dir: Optional[str]=None, kill_cfg: Optional[KillSwitchConfig]=None, demand: float=0.0, supply: float=1.0):
    import os, json
    os.makedirs(cfg.log_dir, exist_ok=True)
    pop=initial[:]
    ks=KillSwitch(kill_cfg or KillSwitchConfig())
    scored=[(c, evaluate(c, sources, root_dir)) for c in pop]
    for gen in range(cfg.generations):
        front=pareto_front(scored)
        elites=sorted(front, key=lambda x: x[1].fitness.vector(), reverse=True)[:cfg.keep_top]
        with open(os.path.join(cfg.log_dir, f"gen_{gen:03d}.jsonl"), "w", encoding="utf-8") as f:
            for cand, res in scored:
                rec={"gen":gen, "candidate": {"transforms":[getattr(t, "name", type(t).__name__) for t in cand.transforms], "pre_emit_functor": cand.pre_emit_functor}, "fitness": res.fitness.vector(), "laws": res.law_results, "elapsed_s": res.elapsed_s, "dist": res.findings_dist}
                f.write(json.dumps(rec)+"
")
        if ks.should_kill(scored, demand=demand, supply=supply): break
        new_pop=[e[0] for e in elites]
        while len(new_pop)<cfg.population:
            parent=random.choice(elites)[0] if elites else random.choice(scored)[0]
            child=Candidate(transforms=parent.transforms[:], pre_emit_functor=parent.pre_emit_functor, thresholds=parent.thresholds, notes=dict(parent.notes))
            if cfg.use_pre_emit_functor and random.random()<0.3: child.pre_emit_functor=not child.pre_emit_functor
            if random.random()<0.5 and len(child.transforms)>1: import random as _r; _r.shuffle(child.transforms)
            if random.random()<0.5:
                cands=[getattr(sca, "DROP_INFO", None), getattr(sca, "ESCALATE_SECURITY", None), getattr(sca, "IDENTITY", None)]
                cands=[x for x in cands if x is not None]
                if cands and (random.random()<0.5 or not child.transforms): child.transforms.append(random.choice(cands))
                elif child.transforms: child.transforms.pop(random.randrange(len(child.transforms)))
            new_pop.append(child)
        pop=new_pop
        scored=[(c, evaluate(c, sources, root_dir)) for c in pop]
    return pareto_front(scored)
