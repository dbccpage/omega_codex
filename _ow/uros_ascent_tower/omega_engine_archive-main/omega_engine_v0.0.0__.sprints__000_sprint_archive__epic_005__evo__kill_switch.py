from __future__ import annotations

import math
import time
from dataclasses import dataclass
from typing import Dict, List


@dataclass
class KillSwitchConfig:
    eff_emergency_floor: float = 1.0
    entropy_floor: float = 0.15
    phantom_demand_threshold: float = 0.7
    debounce_s: float = 2.0

class KillSwitch:
    def __init__(self, cfg: KillSwitchConfig):
        self.cfg = cfg
        self._last_check = 0.0

    def _normalized_entropy(self, counts: Dict[str,int]) -> float:
        total = sum(counts.values())
        if total == 0: return 1.0
        ps = [c/total for c in counts.values() if c>0]
        H = -sum(p*math.log(p) for p in ps)
        K = max(1, len(ps))
        return float(H / math.log(K))

    def _eff_ratio(self, u: float, c: float) -> float:
        return float("inf") if c<=1e-9 else u/c

    def should_kill(self, scored_batch: List[tuple], demand: float=0.0, supply: float=1.0) -> bool:
        now = time.time()
        if now - self._last_check < self.cfg.debounce_s: return False
        self._last_check = now
        if not scored_batch: return False
        utils, costs, dist = [], [], {}
        for _, res in scored_batch:
            utils.append(res.fitness.quality_score)
            costs.append(max(1e-9, res.elapsed_s))
            for k,v in res.findings_dist.items(): dist[k]=dist.get(k,0)+v
        eff = self._eff_ratio(sum(utils)/len(utils), sum(costs)/len(costs))
        if eff < self.cfg.eff_emergency_floor: return True
        ent = self._normalized_entropy(dist)
        if ent < self.cfg.entropy_floor: return True
        if demand > self.cfg.phantom_demand_threshold and supply <= 0.0: return True
        return False
