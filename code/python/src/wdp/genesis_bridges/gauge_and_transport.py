"""Source-23 root gauge normalization and Source-25 marked gauge transport.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations

from typing import Sequence

from ..core import Accepted, Outcome, RefusalCode, Refused, require_int


def root_gauge_normalize(
    table: Sequence[Sequence[int]],
) -> Outcome[tuple[tuple[int, ...], ...]]:
    """Normalize integer excess table to root gauge fixing vertex 0 to potential 0."""
    try:
        t_int = [[require_int(v, f"table[{r}][{c}]") for c, v in enumerate(row)] for r, row in enumerate(table)]
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    n = len(t_int)
    if n == 0 or any(len(row) != n for row in t_int):
        return Refused(RefusalCode.INVALID_INPUT, "Table must be a non-empty square matrix")

    # Vertex potentials relative to root 0: phi[j] = table[0][j]
    phi = [t_int[0][j] for j in range(n)]

    # Normalized matrix: A'[i][j] = table[i][j] - (phi[j] - phi[i])
    norm_table = []
    for i in range(n):
        row = []
        for j in range(n):
            val = t_int[i][j] - (phi[j] - phi[i])
            row.append(val)
        norm_table.append(tuple(row))

    return Accepted(tuple(norm_table))


def verify_marked_transport(
    source_table: Sequence[Sequence[int]],
    markings: Sequence[tuple[int, int, int]],
) -> Outcome[bool]:
    """Verify that marked transport preserves zero loop sum along marked triangles."""
    try:
        t_int = [[require_int(v, "table") for v in row] for row in source_table]
        m_list = [(require_int(i, "i"), require_int(j, "j"), require_int(k, "k")) for i, j, k in markings]
    except (TypeError, ValueError) as err:
        return Refused(RefusalCode.INVALID_INPUT, str(err))

    n = len(t_int)
    for i, j, k in m_list:
        if any(idx < 0 or idx >= n for idx in (i, j, k)):
            return Refused(RefusalCode.INVALID_INPUT, f"Marking indices ({i}, {j}, {k}) out of bounds")
        # Loop sum around triangle: table[i][j] + table[j][k] - table[i][k]
        loop_sum = t_int[i][j] + t_int[j][k] - t_int[i][k]
        if loop_sum != 0:
            return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Nonzero loop curvature at triangle ({i}, {j}, {k}): {loop_sum}")

    return Accepted(True)
