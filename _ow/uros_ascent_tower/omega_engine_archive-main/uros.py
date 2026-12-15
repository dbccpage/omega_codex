from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Dict, Iterable, List, Optional

TIERS = {'U':1, 'R':2, 'O':3, 'S':4}

@dataclass(frozen=True)
class UROSNode:
    level: str
    key: str

@dataclass
class UROSIndex:
    nodes: Dict[str,UROSNode]
    def add(self, artifact: str, level: str):
        assert level in TIERS
        self.nodes[artifact]=UROSNode(level=level,key=artifact)
    def level_of(self, artifact: str) -> Optional[str]:
        n=self.nodes.get(artifact); return n.level if n else None

@dataclass
class UROSHooks:
    is_recognized: Callable[[str], bool]
    triage_label: Callable[[object], Optional[str]]
    has_sovereign_rule: Callable[[str], bool]

def classify_finding(finding, hooks: UROSHooks) -> str:
    key = getattr(finding, "rule", None) or getattr(finding, "message", "")
    if hooks.has_sovereign_rule(key): return "S"
    if hooks.is_recognized(key): return "R"
    tri = hooks.triage_label(finding)
    if tri in ("benign", "malicious"): return "O"
    return "U"

def check_totality(artifacts: List[str], index: UROSIndex) -> List[str]:
    return [a for a in artifacts if index.level_of(a) is None]

def summarize_levels(levels: Iterable[str]) -> Dict[str,int]:
    d=dict.fromkeys(TIERS, 0)
    for lv in levels:
        if lv in d: d[lv]+=1
    return d
