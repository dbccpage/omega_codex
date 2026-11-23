"""GR-002 compatibility re-export of Regge geometry.

Canonical implementation: PO-021
  `omega_research/programs/004_projection_obstruction/021_dewitt_superspace_case_study/code/regge_geometry.py`

AuthorityEffect: None.
"""

from __future__ import annotations

import sys
from pathlib import Path

_PO021_CODE = (
    Path(__file__).resolve().parents[3]
    / "004_projection_obstruction"
    / "021_dewitt_superspace_case_study"
    / "code"
)
# parents: code -> 002_... -> 010_general_relativity -> programs
# Wait: code is under 002, parents[0]=code, [1]=002, [2]=010_gr, [3]=programs. Yes.
if str(_PO021_CODE) not in sys.path:
    sys.path.insert(0, str(_PO021_CODE))

from regge_geometry import (  # noqa: E402
    compute_regge_valency_deficit as _compute_regge_valency_deficit,
    compute_3d_regge_action_minimization as _compute_3d_regge_action_minimization,
    compute_4d_barbero_immirzi_regge_action as _compute_4d_barbero_immirzi_regge_action,
)

def compute_regge_valency_deficit(*args, **kwargs):
    res = _compute_regge_valency_deficit(*args, **kwargs)
    res["authority"] = res.get("authority_effect", "None")
    return res

def compute_3d_regge_action_minimization(*args, **kwargs):
    res = _compute_3d_regge_action_minimization(*args, **kwargs)
    res["authority"] = res.get("authority_effect", "None")
    return res

def compute_4d_barbero_immirzi_regge_action(*args, **kwargs):
    res = _compute_4d_barbero_immirzi_regge_action(*args, **kwargs)
    res["authority"] = res.get("authority_effect", "None")
    return res

__all__ = [
    "compute_regge_valency_deficit",
    "compute_3d_regge_action_minimization",
    "compute_4d_barbero_immirzi_regge_action",
]
