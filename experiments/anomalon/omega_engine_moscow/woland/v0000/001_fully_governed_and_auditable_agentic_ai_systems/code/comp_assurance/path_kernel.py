"""
Evaluated Path Kernel (EPK) and Gluing Defect Calculus.

Implements the formal mathematical foundations from LGGR I-VI and PO-002:
- Trajectory concatenation across boundary slices
- Evaluator gluing defect Delta_E in {-1, 0, 1}
- Path kernel factorization and exact signed residual R_E
- Sample identities: G - L = D and defect cancellation detection
- Vector edge receipts r_e(p) vs scalar policy tallies

AuthorityEffect: None.
"""

from __future__ import annotations

import copy
import math
from dataclasses import dataclass, field
from typing import Any, Callable, Optional, Sequence

import numpy as np


def _is_bool(x: Any) -> bool:
    return isinstance(x, (bool, np.bool_))


def _finite(x: Any) -> bool:
    # float() of an int beyond the float range raises OverflowError instead of
    # returning inf; such a weight is refused, not propagated as an exception type
    # the callers do not expect.
    try:
        return math.isfinite(float(x))
    except (OverflowError, TypeError, ValueError):
        return False


def _check_weights(weights: Sequence[float], label: str) -> None:
    for w in weights:
        if not _finite(w) or w < 0:
            raise ValueError(f"{label} weights must be finite and non-negative, got {w!r}")


def gluing_defect(e1: bool, e2: bool, eg: bool) -> int:
    """
    Compute the evaluator gluing defect Delta_E = eg - (e1 and e2).

    Parameters
    ----------
    e1 : bool
        Local evaluator verdict on stage 1 (Agent 1 / step 1).
    e2 : bool
        Local evaluator verdict on stage 2 (Agent 2 / step 2).
    eg : bool
        Global end-to-end policy verdict on the composed trajectory.

    Returns
    -------
    int
        -1: Negative Gluing Defect (NGD / Local Green, Global Red: L=1, eg=0)
         0: Zero Defect Residual (ZDR / Agreement: eg == L)
        +1: Positive Gluing Defect (PGD / Local Red, Global Green: L=0, eg=1)

    Raises
    ------
    TypeError
        If any input is not a boolean (Python or numpy); 0, 1, 0.0 are rejected.
    """
    if not _is_bool(e1) or not _is_bool(e2) or not _is_bool(eg):
        raise TypeError(
            f"Strict boolean types required for evaluators. "
            f"Received: e1={type(e1).__name__}, e2={type(e2).__name__}, eg={type(eg).__name__}"
        )

    local_product = 1 if (e1 and e2) else 0
    global_val = 1 if eg else 0
    defect = global_val - local_product

    # The defect strictly lies in {-1, 0, 1}
    assert defect in (-1, 0, 1), f"Unexpected defect value {defect}"
    return defect


@dataclass(frozen=True)
class Trajectory:
    """
    A discrete execution trajectory through an agent workflow or state space.
    """

    start_state: str
    end_state: str
    actions: tuple[str, ...] = field(default_factory=tuple)
    metadata: dict[str, Any] = field(default_factory=dict)

    def __post_init__(self):
        if not isinstance(self.start_state, str) or not isinstance(self.end_state, str):
            raise TypeError("Trajectory start_state and end_state must be strings.")


def concat_trajectories(t1: Trajectory, t2: Trajectory) -> Trajectory:
    """
    Concatenate two trajectories across a boundary slice: gamma = t2 * t1.
    Requires t1.end_state == t2.start_state.
    """
    if t1.end_state != t2.start_state:
        raise ValueError(
            f"Boundary slice mismatch: t1 ends at '{t1.end_state}', "
            f"but t2 starts at '{t2.start_state}'."
        )
    return Trajectory(
        start_state=t1.start_state,
        end_state=t2.end_state,
        actions=t1.actions + t2.actions,
        metadata={"composed_from": (copy.deepcopy(t1.metadata), copy.deepcopy(t2.metadata))},
    )


class EvaluatedPathKernel:
    """
    Evaluated Path Kernel (EPK) for discrete state transitions.
    Computes Z_E(b | a) = sum_{gamma in Omega(a, b)} E(gamma) * w(gamma).
    """

    def __init__(
        self,
        trajectories: Sequence[Trajectory],
        weights: Sequence[float],
        evaluator: Callable[[Trajectory], bool],
    ):
        if len(trajectories) != len(weights):
            raise ValueError("Trajectories and weights must have equal length.")
        _check_weights(weights, "Trajectory")

        self.trajectories = tuple(trajectories)
        self.weights = tuple(float(w) for w in weights)
        self.evaluator = evaluator

    def evaluate(self, start: str, end: str) -> float:
        """Compute Z_E(end | start) over all admitted paths."""
        total = 0.0
        for traj, w in zip(self.trajectories, self.weights):
            if traj.start_state == start and traj.end_state == end:
                v = self.evaluator(traj)
                if not _is_bool(v):
                    raise TypeError("Evaluator must return a strict boolean.")
                if v:
                    total += w
        return total


def compute_gluing_residual(
    trajectories_1: Sequence[Trajectory],
    trajectories_2: Sequence[Trajectory],
    weights_1: Sequence[float],
    weights_2: Sequence[float],
    e1: Callable[[Trajectory], bool],
    e2: Callable[[Trajectory], bool],
    eg: Callable[[Trajectory], bool],
) -> float:
    """
    Compute exact signed residual R_E(c, a) = sum_{b, gamma_2, gamma_1} Delta_E * w2 * w1.
    """
    if len(trajectories_1) != len(weights_1) or len(trajectories_2) != len(weights_2):
        raise ValueError("Each trajectory list needs exactly one weight per trajectory.")
    _check_weights(weights_1, "Stage-1")
    _check_weights(weights_2, "Stage-2")
    residual = 0.0
    # Each local verdict is computed once, not once per pair it joins.
    v1s = [e1(t1) for t1 in trajectories_1]
    v2s = [e2(t2) for t2 in trajectories_2]
    for t1, w1, v1 in zip(trajectories_1, weights_1, v1s):
        for t2, w2, v2 in zip(trajectories_2, weights_2, v2s):
            if t1.end_state == t2.start_state:
                t_comp = concat_trajectories(t1, t2)
                vg = eg(t_comp)
                delta = gluing_defect(v1, v2, vg)
                residual += float(delta) * float(w1) * float(w2)
    return residual


def sample_identities(
    evaluations: Sequence[tuple[bool, bool, bool]],
    reported_D: Optional[int] = None,
) -> dict[str, Any]:
    """
    Compute sample identities across a cohort of N evaluations.
    Each item is (e1, e2, eg).

    Identity: G - L = D, where G = sum eg, L = sum (e1 and e2), D = sum Delta_E.
    D computed from the same rows satisfies it by arithmetic, so without
    ``reported_D`` the flag checks nothing. With ``reported_D`` (a defect total
    reported independently, e.g. by the evaluator), ``identity_holds`` is
    G - L == reported_D and can fail (DEV-165).
    """
    n = len(evaluations)
    if n == 0:
        return {
            "n": 0,
            "G": 0,
            "L": 0,
            "D": 0,
            "n_ngd": 0,
            "n_zdr": 0,
            "n_pgd": 0,
            "identity_holds": reported_D is None or reported_D == 0,
            "defect_cancellation": False,
        }

    G = 0
    L = 0
    D = 0
    n_ngd = 0
    n_zdr = 0
    n_pgd = 0

    for e1, e2, eg in evaluations:
        defect = gluing_defect(e1, e2, eg)
        g_val = 1 if eg else 0
        l_val = 1 if (e1 and e2) else 0

        G += g_val
        L += l_val
        D += defect

        if defect == -1:
            n_ngd += 1
        elif defect == 0:
            n_zdr += 1
        elif defect == 1:
            n_pgd += 1

    identity_holds = (G - L == D) if reported_D is None else (G - L == reported_D)
    # Defect cancellation occurs when net defect D == 0 but there are active non-zero defects
    defect_cancellation = D == 0 and (n_ngd > 0 or n_pgd > 0)

    return {
        "n": n,
        "G": G,
        "L": L,
        "D": D,
        "n_ngd": n_ngd,
        "n_zdr": n_zdr,
        "n_pgd": n_pgd,
        "identity_holds": identity_holds,
        "defect_cancellation": defect_cancellation,
    }


def factorizing_dashboard(p_joint: np.ndarray) -> np.ndarray:
    """
    Factorizing dashboard observer Pi_fact(p) = p_u (x) p_v on a 2-node joint distribution.
    Input shape: (2, 2) where sum(p) == 1.
    """
    p = np.asarray(p_joint, dtype=np.float64)
    if p.shape != (2, 2):
        raise ValueError("Joint distribution must have shape (2, 2).")
    if not np.all(np.isfinite(p)) or np.any(p < 0):
        raise ValueError("Joint distribution entries must be finite and non-negative.")
    if not np.isclose(np.sum(p), 1.0, atol=1e-6):
        raise ValueError(f"Joint distribution must sum to 1.0 (got {np.sum(p)}).")

    p_u = np.sum(p, axis=1, keepdims=True)  # marginal of u
    p_v = np.sum(p, axis=0, keepdims=True)  # marginal of v
    return p_u @ p_v


def vector_edge_receipt(p_joint: np.ndarray) -> np.ndarray:
    """
    Compute vector edge receipt r_e(p) = p_uv - Pi_fact(p).
    Preserves signed coordinates and zero-sum property.
    """
    p = np.asarray(p_joint, dtype=np.float64)
    pi = factorizing_dashboard(p)
    return p - pi


def policy_scalar_tally(
    receipts: Sequence[np.ndarray],
    weights: Sequence[float],
    gauges: Sequence[Callable[[np.ndarray], float]],
) -> float:
    """
    Compute scalar policy tally J_{w,g}(p) = sum_e w_e * g_e(r_e).
    """
    if len(receipts) != len(weights) or len(receipts) != len(gauges):
        raise ValueError("Receipts, weights, and gauges must have equal length.")
    total = 0.0
    for r, w, g in zip(receipts, weights, gauges):
        gauge = g(r)
        if not (_finite(w) and _finite(gauge)):
            raise ValueError("Non-finite gauge or weight: a NaN tally passes every threshold test.")
        term = float(w) * float(gauge)
        total += term
        if not math.isfinite(term) or not math.isfinite(total):
            raise ValueError(
                "The tally overflowed the float range; an infinite tally fails every comparison."
            )
    return total
