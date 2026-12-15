from __future__ import annotations

import argparse
import glob
import os
from typing import List, Tuple

import sovereign_code_auditor_v3 as sca
from evo.kill_switch import KillSwitchConfig
from evo.loop import Candidate, EvoConfig, evolve


def load_sources(paths: List[str]) -> List[Tuple[str,str]]:
    files=[]
    for p in paths:
        if os.path.isdir(p): files+=glob.glob(os.path.join(p, "**", "*.py"), recursive=True)
        elif any(ch in p for ch in "*?["): files+=glob.glob(p, recursive=True)
        else: files.append(p)
    pairs=[]; seen=set()
    for fp in files:
        if fp in seen: continue
        seen.add(fp)
        try: pairs.append((fp, open(fp, "r", encoding="utf-8").read()))
        except Exception: pass
    if not pairs: pairs=[("<string>", open("sovereign_code_auditor_v3.py", "r", encoding="utf-8").read())]
    return pairs

def main():
    ap=argparse.ArgumentParser(description="Run evolutionary remodeling over the auditor with categorical law checks.")
    ap.add_argument("--paths", nargs="*", default=["."], help="Files/dirs/globs to audit as corpus")
    ap.add_argument("--gens", type=int, default=5)
    ap.add_argument("--pop", type=int, default=6)
    ap.add_argument("--keep", type=int, default=3)
    ap.add_argument("--pre-emit", action="store_true")
    ap.add_argument("--demand", type=float, default=0.0)
    ap.add_argument("--supply", type=float, default=1.0)
    args=ap.parse_args()
    sources=load_sources(args.paths)
    seed=[
        Candidate(transforms=[getattr(sca, "DROP_INFO", None), getattr(sca, "ESCALATE_SECURITY", None)], pre_emit_functor=args.pre_emit),
        Candidate(transforms=[getattr(sca, "ESCALATE_SECURITY", None)], pre_emit_functor=False),
    ]
    seed=[c for c in seed if all(t is None or hasattr(t, "apply") or hasattr(t, "__call__") for t in c.transforms)]
    cfg=EvoConfig(generations=args.gens, population=args.pop, keep_top=args.keep, use_pre_emit_functor=args.pre_emit)
    kcfg=KillSwitchConfig()
    front=evolve(seed, sources, cfg, root_dir=".", kill_cfg=kcfg, demand=args.demand, supply=args.supply)
    print("Final Pareto front:")
    for cand, res in front:
        names=[getattr(t, "name", type(t).__name__) for t in cand.transforms]
        print({"transforms": names, "pre_emit": cand.pre_emit_functor, "fitness": res.fitness.vector(), "laws": res.law_results, "elapsed_s": res.elapsed_s})
if __name__=="__main__": main()
