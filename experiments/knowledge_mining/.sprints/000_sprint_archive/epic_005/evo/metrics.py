from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from typing import Iterable, List, Sequence, Tuple


def multiset_findings(findings: Iterable) -> Counter:
    return Counter((getattr(f, "rule", ""), getattr(f, "severity", ""), getattr(f, "line", 0), getattr(f, "func", ""), getattr(f, "message", "")) for f in findings)

@dataclass(frozen=True)
class Fitness:
    law_score: float
    quality_score: float
    stability: float
    speed_score: float
    novelty: float
    def vector(self)->Tuple[float,float,float,float,float]:
        return (self.law_score, self.quality_score, self.stability, self.speed_score, self.novelty)

def pareto_dominates(a: Fitness, b: Fitness)->bool:
    av, bv = a.vector(), b.vector()
    return all(x>=y for x,y in zip(av,bv)) and any(x>y for x,y in zip(av,bv))

def pareto_front(items: Sequence[Tuple[object, Fitness]])->List[Tuple[object, Fitness]]:
    front=[]
    for i,(oi,fi) in enumerate(items):
        if not any(j!=i and pareto_dominates(fj,fi) for j,(oj,fj) in enumerate(items)):
            front.append((oi,fi))
    return front
