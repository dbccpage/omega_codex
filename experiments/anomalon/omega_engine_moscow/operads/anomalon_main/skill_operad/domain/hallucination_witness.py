from __future__ import annotations

import hashlib
import json
from dataclasses import asdict, dataclass, field
from typing import Any, Dict, Optional, Sequence, Tuple
from .witness import Witness


@dataclass(frozen=True)
class HallucinationWitness(Witness):
    claimed_source: str
    claimed_target: str
    antibody_name: str
    inner_witness: Witness

    def describe(self) -> str:
        return f"Hallucination detected by {self.antibody_name}: claimed Path({self.claimed_source} == {self.claimed_target}) falsified: {self.inner_witness.describe()}"
