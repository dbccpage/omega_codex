"""
--- yaml
title: _fmt
file_name: _fmt.py
file_location: ~/anomalon/anomalon_kernel/application/services/quantum/_fmt.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Shared formatting utilities for quantum density matrices.

Extracted from surface_code.py and wizard_runner.py (KILL-1 deduplication).
"""

from __future__ import annotations

import numpy as np


def format_density_matrix(rho: np.ndarray) -> str:
    """Format a density matrix as a human-readable string.

    Parameters
    ----------
    rho : np.ndarray
        Square density matrix (complex).

    Returns
    -------
    str
        Multi-line formatted string with real/imag parts.
    """
    n = rho.shape[0]
    lines: list[str] = []
    for i in range(n):
        parts: list[str] = []
        for j in range(n):
            val = rho[i, j]
            re_part, im_part = val.real, val.imag
            if abs(im_part) < 1e-12:
                parts.append(f"{re_part:+.4f}")
            else:
                parts.append(f"{re_part:+.4f}{im_part:+.4f}j")
        lines.append("  " + "  ".join(parts))
    return "\n".join(lines)
