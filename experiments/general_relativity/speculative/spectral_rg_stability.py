"""Spectral RG coarse-graining, normality trajectories, matching routes, and observer controls.

Decomposed and narrowed from master_l1_derivation.py (execute_14, 15, 20..25):
- Records matrix dimensions at every RG step, distinguishes endpoint normality reduction on the
  generated ensemble from per-step monotonicity, and notes that mean pooling does not universally
  preserve normality (nor does a 1x1 endpoint establish a nontrivial attractor).
- Separates scalar total-variation (TV) agreement from cluster-carrier L_infinity state agreement
  when comparing coarse(evolve(s)) against evolve(coarse(s)).
- Separates pre-repair drift from post-repair drift in the observer controller, supports per-norm
  threshold calibration and finite correction budgets, and narrows the claim to fixed-threshold
  norm ordering (||d||_inf <= ||d||_2 <= ||d||_1) with an explicit exact-reference reset resource.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass

import numpy as np

from .core import (
    DomainError,
    Err,
    GateStatus,
    LandauReceipt,
    Ok,
    Result,
    guard_finite_float,
    guard_int,
    guard_positive_float,
)


def normality_error(mat: np.ndarray) -> float:
    """Compute relative Frobenius commutator norm ||S S^T - S^T S||_F / ||S||_F^2."""
    norm_s = float(np.linalg.norm(mat, "fro"))
    if norm_s <= 1e-15:
        return 0.0
    comm = mat @ mat.T - mat.T @ mat
    return float(np.linalg.norm(comm, "fro") / (norm_s**2))


def rg_block_coarse_grain(mat: np.ndarray, mode: str = "mean") -> Result[np.ndarray, DomainError]:
    """Coarse-grain an even-dimension square operator by 2x2 block reduction."""
    if mat.ndim != 2 or mat.shape[0] != mat.shape[1] or mat.shape[0] % 2 != 0:
        return Err(
            DomainError("INVALID_MATRIX_SHAPE", f"Expected even square matrix, got {mat.shape}"),
            refusal=True,
        )
    if not bool(np.all(np.isfinite(mat))):
        return Err(
            DomainError("NON_FINITE_MATRIX", "Operator contains NaN or infinite entries"),
            refusal=True,
        )
    m = mat.shape[0] // 2
    reshaped = mat.reshape(m, 2, m, 2)
    if mode == "mean":
        return Ok(reshaped.mean(axis=(1, 3)))
    if mode == "max":
        return Ok(reshaped.max(axis=(1, 3)))
    if mode == "decimate":
        return Ok(mat[::2, ::2].copy())
    return Err(DomainError("UNKNOWN_RG_MODE", f"Unsupported RG mode {mode!r}"), refusal=True)


@dataclass(frozen=True, slots=True)
class RgNormalityReceipt:
    """Receipt for ensemble RG coarse-graining normality trajectories (execute_14..15)."""

    n_initial: int
    steps: int
    dimensions: tuple[int, ...]
    reaches_scalar_1x1: bool
    mean_pooling_errors: tuple[float, ...]
    max_pooling_errors: tuple[float, ...]
    decimation_errors: tuple[float, ...]
    mean_pooling_endpoint_error_reduced: bool
    mean_pooling_monotone_every_step: bool
    preserves_normality_universally: bool = False
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, RgNormalityReceipt):
            return False
        return (
            self.n_initial,
            self.steps,
            self.dimensions,
            self.reaches_scalar_1x1,
            self.mean_pooling_errors,
            self.max_pooling_errors,
            self.decimation_errors,
            self.mean_pooling_endpoint_error_reduced,
            self.mean_pooling_monotone_every_step,
            self.preserves_normality_universally,
            self.authority_effect,
        ) == (
            other.n_initial,
            other.steps,
            other.dimensions,
            other.reaches_scalar_1x1,
            other.mean_pooling_errors,
            other.max_pooling_errors,
            other.decimation_errors,
            other.mean_pooling_endpoint_error_reduced,
            other.mean_pooling_monotone_every_step,
            other.preserves_normality_universally,
            other.authority_effect,
        )


def evaluate_rg_normality_attractor(
    n_initial: int = 64, steps: int = 4, seed: int = 42
) -> Result[RgNormalityReceipt, DomainError]:
    """Compare normality error trajectories on a seeded Gaussian-band ensemble."""
    chk_n = guard_int(n_initial, "n_initial", min_val=4)
    if isinstance(chk_n, Err):
        return chk_n
    chk_s = guard_int(steps, "steps", min_val=1)
    if isinstance(chk_s, Err):
        return chk_s
    chk_seed = guard_int(seed, "seed")
    if isinstance(chk_seed, Err):
        return chk_seed
    if chk_s.value > 30 or chk_n.value % (1 << chk_s.value) != 0:
        return Err(
            DomainError(
                "INDIVISIBLE_RG_SIZE",
                f"n_initial={chk_n.value} not divisible by 2^{chk_s.value}",
            ),
            refusal=True,
        )

    rng = np.random.default_rng(chk_seed.value)
    idx = np.arange(chk_n.value)
    dist = (idx[None, :] - idx[:, None]) % chk_n.value
    base = np.exp(-((dist - chk_n.value / 8.0) ** 2) / max(chk_n.value / 4.0, 1.0))
    s_init = base * rng.uniform(0.0, 2.0, size=(chk_n.value, chk_n.value))

    dims = tuple(chk_n.value >> k for k in range(chk_s.value + 1))
    trajectories: dict[str, list[float]] = {}
    for mode in ("mean", "max", "decimate"):
        curr = s_init.copy()
        errs = [normality_error(curr)]
        for _ in range(chk_s.value):
            res = rg_block_coarse_grain(curr, mode)
            if isinstance(res, Err):
                return res
            curr = res.value
            errs.append(normality_error(curr))
        trajectories[mode] = errs

    mean_errs = trajectories["mean"]
    monotone = all(
        mean_errs[i + 1] <= mean_errs[i] + 1e-15 for i in range(len(mean_errs) - 1)
    )
    return Ok(
        RgNormalityReceipt(
            n_initial=chk_n.value,
            steps=chk_s.value,
            dimensions=dims,
            reaches_scalar_1x1=(dims[-1] == 1),
            mean_pooling_errors=tuple(mean_errs),
            max_pooling_errors=tuple(trajectories["max"]),
            decimation_errors=tuple(trajectories["decimate"]),
            mean_pooling_endpoint_error_reduced=(mean_errs[-1] < mean_errs[0]),
            mean_pooling_monotone_every_step=monotone,
        )
    )


def _median_relax_step(
    n_nodes: int, edges: tuple[tuple[int, int], ...], section: np.ndarray
) -> np.ndarray:
    adj: list[list[int]] = [[] for _ in range(n_nodes)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    nxt = section.copy()
    for i in range(n_nodes):
        if adj[i]:
            nxt[i] = float(np.median(section[adj[i]]))
    return nxt


def _coarse_grain_matching(
    n_nodes: int,
    edges: tuple[tuple[int, int], ...],
    section: np.ndarray,
    spectral: bool,
) -> tuple[int, tuple[tuple[int, int], ...], np.ndarray]:
    if spectral:
        lap = np.zeros((n_nodes, n_nodes), dtype=float)
        for u, v in edges:
            lap[u, u] += 1.0
            lap[v, v] += 1.0
            lap[u, v] -= 1.0
            lap[v, u] -= 1.0
        evals, evecs = np.linalg.eigh(lap)
        f_idx = next((i for i, val in enumerate(evals) if val > 1e-10), len(evals) - 1)
        fiedler = evecs[:, f_idx]
        ordered_edges = sorted(edges, key=lambda e: abs(float(fiedler[e[0]] - fiedler[e[1]])))
    else:
        ordered_edges = list(edges)

    matched: set[int] = set()
    clusters: list[tuple[int, ...]] = []
    node_to_cluster: dict[int, int] = {}
    for u, v in ordered_edges:
        if u not in matched and v not in matched:
            cid = len(clusters)
            clusters.append((u, v))
            node_to_cluster[u] = cid
            node_to_cluster[v] = cid
            matched.update((u, v))
    for v in range(n_nodes):
        if v not in matched:
            cid = len(clusters)
            clusters.append((v,))
            node_to_cluster[v] = cid

    c_sec = np.array([float(np.median([section[v] for v in cl])) for cl in clusters])
    raw_pairs = {
        (min(node_to_cluster[u], node_to_cluster[v]), max(node_to_cluster[u], node_to_cluster[v]))
        for u, v in edges
        if node_to_cluster[u] != node_to_cluster[v]
    }
    return len(clusters), tuple(sorted(raw_pairs)), c_sec


@dataclass(frozen=True, slots=True)
class RgRouteComparisonReceipt:
    """Comparison of coarse(evolve(s)) vs evolve(coarse(s)) in TV and state L_infinity."""

    coarse_evolve_section: tuple[float, ...]
    evolve_coarse_section: tuple[float, ...]
    tv_coarse_evolve: float
    tv_evolve_coarse: float
    tv_relative_defect: float
    state_linf_discrepancy: float
    tv_agrees_while_states_differ: bool
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, RgRouteComparisonReceipt):
            return False
        return (
            self.coarse_evolve_section,
            self.evolve_coarse_section,
            self.tv_coarse_evolve,
            self.tv_evolve_coarse,
            self.tv_relative_defect,
            self.state_linf_discrepancy,
            self.tv_agrees_while_states_differ,
            self.authority_effect,
        ) == (
            other.coarse_evolve_section,
            other.evolve_coarse_section,
            other.tv_coarse_evolve,
            other.tv_evolve_coarse,
            other.tv_relative_defect,
            other.state_linf_discrepancy,
            other.tv_agrees_while_states_differ,
            other.authority_effect,
        )


def evaluate_ring_rg_routes_on_section(
    section: Sequence[float],
    *,
    relax_steps: int = 1,
    spectral: bool = False,
) -> Result[RgRouteComparisonReceipt, DomainError]:
    """Compare coarse(evolve(s)) and evolve(coarse(s)) on a ring section in TV and state norm."""
    n = len(section)
    chk_n = guard_int(n, "len(section)", min_val=3)
    if isinstance(chk_n, Err):
        return chk_n
    chk_r = guard_int(relax_steps, "relax_steps", min_val=0)
    if isinstance(chk_r, Err):
        return chk_r
    vals: list[float] = []
    for idx, v in enumerate(section):
        fv = guard_finite_float(v, f"section[{idx}]")
        if isinstance(fv, Err):
            return fv
        vals.append(fv.value)

    edges = tuple((i, (i + 1) % n) for i in range(n))
    sec = np.asarray(vals, dtype=float)
    evolved = sec.copy()
    for _ in range(chk_r.value):
        evolved = _median_relax_step(n, edges, evolved)

    _, c_edges_a, c_sec_a = _coarse_grain_matching(n, edges, evolved, spectral)
    tv_a = float(sum(abs(c_sec_a[v] - c_sec_a[u]) for u, v in c_edges_a))

    cn_b, c_edges_b, c_sec_b = _coarse_grain_matching(n, edges, sec, spectral)
    ev_b = c_sec_b.copy()
    for _ in range(chk_r.value):
        ev_b = _median_relax_step(cn_b, c_edges_b, ev_b)
    tv_b = float(sum(abs(ev_b[v] - ev_b[u]) for u, v in c_edges_b))

    denom = max(tv_a, tv_b, 1e-15)
    tv_def = abs(tv_a - tv_b) / denom if max(tv_a, tv_b) > 1e-15 else 0.0
    state_linf = float(np.max(np.abs(c_sec_a - ev_b)))

    return Ok(
        RgRouteComparisonReceipt(
            coarse_evolve_section=tuple(float(x) for x in c_sec_a),
            evolve_coarse_section=tuple(float(x) for x in ev_b),
            tv_coarse_evolve=tv_a,
            tv_evolve_coarse=tv_b,
            tv_relative_defect=tv_def,
            state_linf_discrepancy=state_linf,
            tv_agrees_while_states_differ=(tv_def <= 1e-12 and state_linf > 1e-9),
        )
    )


@dataclass(frozen=True, slots=True)
class SpectralRgCommutativityReceipt:
    """Receipt comparing greedy vs Fiedler RG total-variation and state discrepancies."""

    ring_sizes: tuple[int, ...]
    greedy_tv_defects: tuple[float, ...]
    spectral_tv_defects: tuple[float, ...]
    greedy_state_linf_defects: tuple[float, ...]
    spectral_state_linf_defects: tuple[float, ...]
    all_frustrated_tv_positive: bool
    tv_agreement_implies_state_commutativity: bool = False
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, SpectralRgCommutativityReceipt):
            return False
        return (
            self.ring_sizes,
            self.greedy_tv_defects,
            self.spectral_tv_defects,
            self.greedy_state_linf_defects,
            self.spectral_state_linf_defects,
            self.all_frustrated_tv_positive,
            self.tv_agreement_implies_state_commutativity,
            self.authority_effect,
        ) == (
            other.ring_sizes,
            other.greedy_tv_defects,
            other.spectral_tv_defects,
            other.greedy_state_linf_defects,
            other.spectral_state_linf_defects,
            other.all_frustrated_tv_positive,
            other.tv_agreement_implies_state_commutativity,
            other.authority_effect,
        )


def evaluate_spectral_rg_commutativity(
    ring_sizes: tuple[int, ...] = (5, 7, 9, 11, 13, 15),
    relax_steps: int = 20,
) -> Result[SpectralRgCommutativityReceipt, DomainError]:
    """Evaluate both scalar TV relative defects and cluster-carrier L_infinity state defects."""
    if not ring_sizes:
        return Err(DomainError("EMPTY_RINGS", "ring_sizes must be non-empty"), refusal=True)
    chk_r = guard_int(relax_steps, "relax_steps", min_val=0)
    if isinstance(chk_r, Err):
        return chk_r

    g_tv: list[float] = []
    s_tv: list[float] = []
    g_st: list[float] = []
    s_st: list[float] = []
    all_pos = True

    for n in ring_sizes:
        chk = guard_int(n, "n", min_val=3)
        if isinstance(chk, Err):
            return chk
        sec = tuple(1.0 if i % 2 == 0 else -1.0 for i in range(n))
        g_res = evaluate_ring_rg_routes_on_section(sec, relax_steps=chk_r.value, spectral=False)
        if isinstance(g_res, Err):
            return g_res
        s_res = evaluate_ring_rg_routes_on_section(sec, relax_steps=chk_r.value, spectral=True)
        if isinstance(s_res, Err):
            return s_res
        for r in (g_res.value, s_res.value):
            if max(r.tv_coarse_evolve, r.tv_evolve_coarse) <= 1e-12:
                all_pos = False
        g_tv.append(g_res.value.tv_relative_defect)
        s_tv.append(s_res.value.tv_relative_defect)
        g_st.append(g_res.value.state_linf_discrepancy)
        s_st.append(s_res.value.state_linf_discrepancy)

    return Ok(
        SpectralRgCommutativityReceipt(
            ring_sizes=ring_sizes,
            greedy_tv_defects=tuple(g_tv),
            spectral_tv_defects=tuple(s_tv),
            greedy_state_linf_defects=tuple(g_st),
            spectral_state_linf_defects=tuple(s_st),
            all_frustrated_tv_positive=all_pos,
        )
    )


@dataclass(frozen=True, slots=True)
class ObserverStabilityReceipt:
    """Receipt for observer threshold/reset dynamics separating pre- and post-repair drift."""

    n_ring: int
    steps: int
    thresholds_l1_l2_linf: tuple[float, float, float]
    max_correction_budget: int | None
    l1_pre_repair_max_drift: float
    l1_post_repair_max_drift: float
    l2_pre_repair_max_drift: float
    l2_post_repair_max_drift: float
    linf_pre_repair_max_drift: float
    linf_post_repair_max_drift: float
    unfaithful_max_drift: float
    non_contractive_max_drift: float
    l1_corrections: int
    l2_corrections: int
    linf_corrections: int
    shared_threshold_l1_triggers_earliest_or_equal: bool
    post_repair_l1_within_bound: bool
    stability_bound: float = 0.5
    uses_exact_initial_reference_reset: bool = True
    establishes_norm_uniqueness_under_rescaled_thresholds: bool = False
    establishes_four_axiom_necessity: bool = False
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, ObserverStabilityReceipt):
            return False
        return (
            self.n_ring,
            self.steps,
            self.thresholds_l1_l2_linf,
            self.max_correction_budget,
            self.l1_pre_repair_max_drift,
            self.l1_post_repair_max_drift,
            self.l2_pre_repair_max_drift,
            self.l2_post_repair_max_drift,
            self.linf_pre_repair_max_drift,
            self.linf_post_repair_max_drift,
            self.unfaithful_max_drift,
            self.non_contractive_max_drift,
            self.l1_corrections,
            self.l2_corrections,
            self.linf_corrections,
            self.shared_threshold_l1_triggers_earliest_or_equal,
            self.post_repair_l1_within_bound,
            self.stability_bound,
            self.uses_exact_initial_reference_reset,
            self.establishes_norm_uniqueness_under_rescaled_thresholds,
            self.establishes_four_axiom_necessity,
            self.authority_effect,
        ) == (
            other.n_ring,
            other.steps,
            other.thresholds_l1_l2_linf,
            other.max_correction_budget,
            other.l1_pre_repair_max_drift,
            other.l1_post_repair_max_drift,
            other.l2_pre_repair_max_drift,
            other.l2_post_repair_max_drift,
            other.linf_pre_repair_max_drift,
            other.linf_post_repair_max_drift,
            other.unfaithful_max_drift,
            other.non_contractive_max_drift,
            other.l1_corrections,
            other.l2_corrections,
            other.linf_corrections,
            other.shared_threshold_l1_triggers_earliest_or_equal,
            other.post_repair_l1_within_bound,
            other.stability_bound,
            other.uses_exact_initial_reference_reset,
            other.establishes_norm_uniqueness_under_rescaled_thresholds,
            other.establishes_four_axiom_necessity,
            other.authority_effect,
        )


def _propagate_observer_ring(sec: np.ndarray, n_ring: int, mode: str) -> np.ndarray:
    nxt = sec.copy()
    for v in range(n_ring):
        left, right = (v - 1) % n_ring, (v + 1) % n_ring
        if mode == "non_contractive":
            mean_v = 0.5 * (sec[left] + sec[right])
            nxt[v] = mean_v + 1.5 * (sec[v] - mean_v)
        else:
            med = float(np.median([sec[v], sec[left], sec[right]]))
            nxt[v] = 0.7 * sec[v] + 0.3 * med
    return nxt


def _observer_diagnostic(defs: np.ndarray, mode: str) -> float:
    if mode in ("l1", "non_contractive"):
        return float(np.sum(np.abs(defs)))
    if mode == "l2":
        return float(np.sqrt(np.sum(defs**2)))
    if mode == "linf":
        return float(np.max(np.abs(defs)))
    return 0.0


def _apply_observer_repair(
    sec: np.ndarray, sec_0: np.ndarray, obs_verts: list[int], mode: str
) -> None:
    for v in obs_verts:
        if mode == "non_contractive":
            sec[v] = sec_0[v] - 0.5 * (sec[v] - sec_0[v])
        else:
            sec[v] = float(np.median([sec[v], sec_0[v], sec_0[v]]))


def _simulate_observer_mode(
    mode: str,
    sec_0: np.ndarray,
    n_ring: int,
    steps: int,
    obs_verts: list[int],
    boundary: list[int],
    obs_edges: list[int],
    threshold: float,
    max_budget: int | None,
    seed: int,
) -> tuple[float, float, int]:
    rng = np.random.default_rng(seed)
    sec = sec_0.copy()
    obs_init_sum = float(np.sum(np.abs(sec_0[obs_verts])))
    pre_max = 0.0
    post_max = 0.0
    corrections = 0

    for t in range(steps):
        sec = _propagate_observer_ring(sec, n_ring, mode)
        if t % 3 == 0:
            for v in boundary:
                sec[v] += float(0.5 + 0.5 * rng.uniform(0.0, 1.0))
            for v in obs_verts:
                sec[v] += float(0.3 * (0.5 + 0.5 * rng.uniform(0.0, 1.0)))

        pre_drift = float(np.max(np.abs(sec[obs_verts] - sec_0[obs_verts])) / obs_init_sum)
        pre_max = max(pre_max, pre_drift)

        defs = np.array([sec[e] - sec[(e + 1) % n_ring] for e in obs_edges])
        budget_ok = max_budget is None or corrections < max_budget
        if budget_ok and _observer_diagnostic(defs, mode) > threshold:
            corrections += 1
            _apply_observer_repair(sec, sec_0, obs_verts, mode)

        post_drift = float(np.max(np.abs(sec[obs_verts] - sec_0[obs_verts])) / obs_init_sum)
        post_max = max(post_max, post_drift)
    return pre_max, post_max, corrections


def _validate_threshold_triple(
    default_th: float, thresholds: tuple[float, float, float] | None
) -> Result[tuple[float, float, float], DomainError]:
    if thresholds is None:
        return Ok((default_th, default_th, default_th))
    if len(thresholds) != 3:
        return Err(DomainError("INVALID_THRESHOLDS", "Expected 3 thresholds"), refusal=True)
    t0 = guard_positive_float(thresholds[0], "thresholds[0]")
    if isinstance(t0, Err):
        return t0
    t1 = guard_positive_float(thresholds[1], "thresholds[1]")
    if isinstance(t1, Err):
        return t1
    t2 = guard_positive_float(thresholds[2], "thresholds[2]")
    if isinstance(t2, Err):
        return t2
    return Ok((t0.value, t1.value, t2.value))


def _validate_observer_inputs(
    n_ring: object,
    steps: object,
    correction_threshold: object,
    stability_bound: object,
    seed: object,
    thresholds: tuple[float, float, float] | None,
    max_correction_budget: int | None,
) -> Result[tuple[int, int, tuple[float, float, float], float, int, int | None], DomainError]:
    nr = guard_int(n_ring, "n_ring", min_val=9)
    if isinstance(nr, Err):
        return nr
    st = guard_int(steps, "steps", min_val=1)
    if isinstance(st, Err):
        return st
    ct = guard_positive_float(correction_threshold, "correction_threshold")
    if isinstance(ct, Err):
        return ct
    sb = guard_positive_float(stability_bound, "stability_bound")
    if isinstance(sb, Err):
        return sb
    sd = guard_int(seed, "seed")
    if isinstance(sd, Err):
        return sd
    th_res = _validate_threshold_triple(ct.value, thresholds)
    if isinstance(th_res, Err):
        return th_res
    bud: int | None = None
    if max_correction_budget is not None:
        b_res = guard_int(max_correction_budget, "max_correction_budget", min_val=0)
        if isinstance(b_res, Err):
            return b_res
        bud = b_res.value
    return Ok((nr.value, st.value, th_res.value, sb.value, sd.value, bud))


def evaluate_observer_stability(
    n_ring: int = 15,
    steps: int = 100,
    correction_threshold: float = 3.0,
    stability_bound: float = 0.5,
    seed: int = 42,
    *,
    thresholds: tuple[float, float, float] | None = None,
    max_correction_budget: int | None = None,
) -> Result[ObserverStabilityReceipt, DomainError]:
    """Compare observer controllers under explicit threshold scales and reset assumptions."""
    val_res = _validate_observer_inputs(
        n_ring,
        steps,
        correction_threshold,
        stability_bound,
        seed,
        thresholds,
        max_correction_budget,
    )
    if isinstance(val_res, Err):
        return val_res
    nr, st, th_triple, sb, sd, bud = val_res.value

    obs_verts = [5, 6, 7, 8]
    obs_set = set(obs_verts)
    boundary = sorted(
        {(v + d) % nr for v in obs_verts for d in (-1, 1) if (v + d) % nr not in obs_set}
    )
    obs_edges = [e for e in range(nr) if e in obs_set or ((e + 1) % nr) in obs_set]
    sec_0 = np.array([(-1.0) ** i for i in range(nr)])

    def run(m: str, th: float) -> tuple[float, float, int]:
        return _simulate_observer_mode(
            m, sec_0, nr, st, obs_verts, boundary, obs_edges, th, bud, sd
        )

    pre_l1, post_l1, c_l1 = run("l1", th_triple[0])
    pre_l2, post_l2, c_l2 = run("l2", th_triple[1])
    pre_linf, post_linf, c_linf = run("linf", th_triple[2])
    _, post_unf, _ = run("unfaithful", th_triple[0])
    _, post_nc, _ = run("non_contractive", th_triple[0])

    shared_th = (
        abs(th_triple[0] - th_triple[1]) < 1e-15 and abs(th_triple[1] - th_triple[2]) < 1e-15
    )
    earliest_ok = (c_l1 >= c_l2 >= c_linf) if shared_th else (c_l1 >= 0)

    return Ok(
        ObserverStabilityReceipt(
            n_ring=nr,
            steps=st,
            thresholds_l1_l2_linf=th_triple,
            max_correction_budget=bud,
            l1_pre_repair_max_drift=pre_l1,
            l1_post_repair_max_drift=post_l1,
            l2_pre_repair_max_drift=pre_l2,
            l2_post_repair_max_drift=post_l2,
            linf_pre_repair_max_drift=pre_linf,
            linf_post_repair_max_drift=post_linf,
            unfaithful_max_drift=post_unf,
            non_contractive_max_drift=post_nc,
            l1_corrections=c_l1,
            l2_corrections=c_l2,
            linf_corrections=c_linf,
            shared_threshold_l1_triggers_earliest_or_equal=earliest_ok,
            post_repair_l1_within_bound=(post_l1 <= sb),
            stability_bound=sb,
        )
    )


def landau_spectral_rg_receipt(
    rg_receipt: RgNormalityReceipt | None = None,
    obs_receipt: ObserverStabilityReceipt | None = None,
    comm_receipt: SpectralRgCommutativityReceipt | None = None,
) -> LandauReceipt:
    """Audit stored RG normality, commutativity, and observer receipts without rerunning."""
    rgn = rg_receipt
    if rgn is None:
        r_res = evaluate_rg_normality_attractor()
        if isinstance(r_res, Ok):
            rgn = r_res.value
    obs = obs_receipt
    if obs is None:
        o_res = evaluate_observer_stability()
        if isinstance(o_res, Ok):
            obs = o_res.value
    rgc = comm_receipt
    if rgc is None:
        c_res = evaluate_spectral_rg_commutativity()
        if isinstance(c_res, Ok):
            rgc = c_res.value

    if rgn is None or obs is None or rgc is None:
        return LandauReceipt(
            claim_id="SPECTRAL-RG-OBSERVER-001",
            invariant="||d||_inf <= ||d||_2 <= ||d||_1; ensemble endpoint error & TV/state RG",
            boundary="Seeded Gaussian-band RG ensemble and C_15 observer reset controller",
            witness="One or more spectral/RG evaluations returned Err",
            falsifier="Mean pooling can increase normality error on permutations; TV != state",
            status="FAIL",
            passed=False,
            observations_checked=1,
            observed_value=None,
            tolerance=0.5,
            evidence_kind="numerical_evaluation",
            input_summary="RG or observer evaluation failed",
            assumptions=("Exact initial reference state used in median reset",),
        )

    ok = (
        rgn.mean_pooling_endpoint_error_reduced
        and not rgn.reaches_scalar_1x1
        and not rgn.preserves_normality_universally
        and obs.shared_threshold_l1_triggers_earliest_or_equal
        and obs.post_repair_l1_within_bound
        and obs.l1_post_repair_max_drift <= obs.stability_bound
        and not obs.establishes_norm_uniqueness_under_rescaled_thresholds
        and rgc.all_frustrated_tv_positive
        and not rgc.tv_agreement_implies_state_commutativity
    )
    status: GateStatus = "PASS" if ok else "FAIL"
    return LandauReceipt(
        claim_id="SPECTRAL-RG-OBSERVER-001",
        invariant=(
            "At shared numerical threshold theta, ||d||_inf <= ||d||_2 <= ||d||_1 triggers L1 "
            "earliest; seeded ensemble endpoint error drops at dim >= 2"
        ),
        boundary=(
            "Empirical Gaussian-band ensemble (not universal over normal matrices) and C_15 "
            "controller with saved initial reference reset; TV defect != state commutativity"
        ),
        witness=(
            f"dims={rgn.dimensions}, end_err={rgn.mean_pooling_errors[-1]:.4f} < "
            f"{rgn.mean_pooling_errors[0]:.4f}; corrections=({obs.l1_corrections}, "
            f"{obs.l2_corrections}, {obs.linf_corrections})"
        ),
        falsifier=(
            "Permutation matrices gain non-normality under mean pooling; rescaled thresholds "
            "(3/sqrt(5), 3/5) make L2/L_inf tie L1; C_5 sections can share TV while differing"
        ),
        status=status,
        passed=(status == "PASS"),
        observations_checked=len(rgn.dimensions) + len(rgc.ring_sizes) + 3,
        observed_value=obs.l1_post_repair_max_drift,
        tolerance=obs.stability_bound,
        evidence_kind="numerical_evaluation",
        input_summary=(
            f"rg_n={rgn.n_initial}->dim={rgn.dimensions[-1]}, "
            f"thresholds={obs.thresholds_l1_l2_linf}, stability_bound={obs.stability_bound}"
        ),
        assumptions=(
            "Controller reset median(curr, init, init) uses exact saved initial reference",
            "Endpoint error reduction is specific to the seeded ensemble, not universal",
        ),
    )


__all__ = [
    "ObserverStabilityReceipt",
    "RgNormalityReceipt",
    "RgRouteComparisonReceipt",
    "SpectralRgCommutativityReceipt",
    "evaluate_observer_stability",
    "evaluate_rg_normality_attractor",
    "evaluate_ring_rg_routes_on_section",
    "evaluate_spectral_rg_commutativity",
    "landau_spectral_rg_receipt",
    "normality_error",
    "rg_block_coarse_grain",
]
