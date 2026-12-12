"""L1 Forgetful Functor & Information Loss Component Module (GR-002 / PO-012).

Forgetful Functor L1 -> L2 Information Loss Diagnostic.
AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any

import numpy as np


def evaluate_forgetful_functor_l1_l2(cochain: np.ndarray) -> dict[str, Any]:
    """Quantify information loss under forgetful map L1 -> L2."""
    arr = np.asarray(cochain, dtype=float)
    norm_l1 = float(np.sum(np.abs(arr)))
    norm_l2 = float(np.linalg.norm(arr, 2))
    info_loss = norm_l1 - norm_l2
    d = len(arr)
    theoretical_max = norm_l2 * (np.sqrt(d) - 1.0)

    return {
        "cochain_dim": d,
        "norm_l1": norm_l1,
        "norm_l2": norm_l2,
        "information_loss": info_loss,
        "theoretical_max_loss": float(theoretical_max),
        "forgetful_functor_loss_certified": bool(info_loss >= -1e-12),
        "authority": "None",
    }


__all__ = ["evaluate_forgetful_functor_l1_l2"]
