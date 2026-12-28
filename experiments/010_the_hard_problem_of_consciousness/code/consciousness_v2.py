#!/usr/bin/env python3
"""consciousness_v2.py -- Mathematically Repaired Structural Integration & Cohomology Testbed.

STATUS: RUN 2026-12-27 -- `python3 consciousness_v2.py` exited 0 with
"ALL 6 ADVERSARIAL RED-TEAM SUITES PASSED." (Python 3.12.3, numpy 1.26.4,
scipy 1.11.4). Full stdout is recorded in ../REPAIR-AUDIT-2026-12-27.md.
One correction was made during the run: the Test 1 inline comment's expected
defect (0.25) undercounted the affected edges; the recomputed exact defect is
0.5 (edges (0,1) and (1,3) each contribute trace distance 2.0). The assert
now checks the recomputed value. See the audit document for the derivation.
Requires: Python 3.11+, numpy, scipy.

Fixes all 10 audited defects of consciousness.py / quantum_presheaf.py / h1_monotonicity_theorem.md:
  1. Renames ||delta^0(rho)||_1 honestly to `coboundary_defect` (0-coboundary norm, NOT H^1).
  2. Implements SubsystemPresheaf (monotone subsystem assignment S(x) subset U -> strict functoriality
     + Global Consistent Extension theorem repairing Theorem 1 (1)=>(2) on arbitrary posets).
  3. Implements TRUE H^1 via (a) exact LP quotient norm inf_phi ||alpha - delta^0 phi||_1 (vanishes
     identically on ALL trees regardless of heterogeneity) and (b) Abramsky-Brandenburger
     Contextual Fraction CF via LP (exact sharp phase transition CF(eta) = max(0, 1 - 1.5*eta)
     on the noisy Specker 3-cycle with perfect pairwise binding B = 1.0!).
  4. Fixes build_recurrent (replaces redundant all-to-all DAG with genuine folded Markov mechanisms
     and sparse non-redundant causal diamonds).
  5. Replaces broken purity heuristic Phi_Q with exact von Neumann QMI, bidirectional dynamical
     Phi_dyn, and explicit finite Kan-extension gap Phi_Kan (proving Phi and H^1 are independent!).
  6. Replaces tautological DecoherenceFunctional with Kraus-history D(a,b) = Tr(C_b rho_0 C_a^dag)
     using initial_state properly and testing Sorkin I_3 against non-bilinear perturbations.
  7. Implements law-verified Store and CausalCofree comonads.
  8. Runs an automated adversarial red-team suite reproducing every counterexample & fix.
"""
from __future__ import annotations

import math
from dataclasses import dataclass, field
from itertools import combinations, product
from typing import Callable, Dict, FrozenSet, Generic, List, Optional, Sequence, Tuple, TypeVar

import numpy as np
from scipy.optimize import linprog


# =============================================================================
# 1. EXACT DENSITY MATRIX & SUBSYSTEM PARTIAL TRACE (FIXED)
# =============================================================================
class DensityMatrix:
    """Finite-dimensional density matrix backed by complex numpy ndarray."""

    def __init__(self, mat: np.ndarray, check: bool = True) -> None:
        arr = np.asarray(mat, dtype=np.complex128)
        if arr.ndim != 2 or arr.shape[0] != arr.shape[1]:
            raise ValueError(f'DensityMatrix must be square, got {arr.shape}')
        if check:
            if not np.allclose(arr, arr.conj().T, atol=1e-9):
                raise ValueError('DensityMatrix is not Hermitian')
            if not np.isclose(np.trace(arr).real, 1.0, atol=1e-7):
                raise ValueError(f'DensityMatrix trace != 1: {np.trace(arr)}')
            eigs = np.linalg.eigvalsh(arr)
            if np.min(eigs) < -1e-7:
                raise ValueError(f'DensityMatrix not positive semidefinite: min eig={np.min(eigs)}')
        self.mat = arr
        self.dim = arr.shape[0]

    @staticmethod
    def pure(vec: Sequence[complex]) -> 'DensityMatrix':
        v = np.asarray(vec, dtype=np.complex128)
        nrm = np.linalg.norm(v)
        if nrm < 1e-15:
            raise ValueError('Zero state vector')
        v = v / nrm
        return DensityMatrix(np.outer(v, v.conj()))

    @staticmethod
    def maximally_mixed(dim: int) -> 'DensityMatrix':
        return DensityMatrix(np.eye(dim, dtype=np.complex128) / float(dim))

    @staticmethod
    def tensor(a: 'DensityMatrix', b: 'DensityMatrix') -> 'DensityMatrix':
        return DensityMatrix(np.kron(a.mat, b.mat))

    def depolarize(self, lam: float) -> 'DensityMatrix':
        return DensityMatrix((1.0 - lam) * self.mat + lam * np.eye(self.dim) / float(self.dim))

    def trace_distance(self, other: 'DensityMatrix') -> float:
        """Schatten 1-norm ||rho - sigma||_1 (in [0, 2])."""
        if self.dim != other.dim:
            raise ValueError(f'Dimension mismatch: {self.dim} vs {other.dim}')
        s = np.linalg.svd(self.mat - other.mat, compute_uv=False)
        return float(np.sum(s))

    def von_neumann_entropy(self) -> float:
        """Exact von Neumann entropy S(rho) = -Tr(rho log2 rho) in bits."""
        eigs = np.linalg.eigvalsh(self.mat)
        eigs = eigs[eigs > 1e-14]
        return float(-np.sum(eigs * np.log2(eigs)))

    def partial_trace_subsystems(self, dims: Sequence[int], keep: Sequence[int]) -> 'DensityMatrix':
        """Exact arbitrary-subsystem partial trace over tensor product of registers with `dims`."""
        n = len(dims)
        keep_set = set(keep)
        if int(np.prod(dims)) != self.dim:
            raise ValueError('Product of register dims does not match matrix dim')
        keep_ordered = sorted(keep_set)
        trace_out = [i for i in range(n) if i not in keep_set]
        tensor = self.mat.reshape(list(dims) + list(dims))
        # Permute axes so kept indices come first, traced-out indices last
        perm = keep_ordered + trace_out + [n + i for i in keep_ordered] + [n + i for i in trace_out]
        tensor = np.transpose(tensor, perm)
        d_keep = int(np.prod([dims[i] for i in keep_ordered])) if keep_ordered else 1
        d_tr = int(np.prod([dims[i] for i in trace_out])) if trace_out else 1
        reshaped = tensor.reshape(d_keep, d_tr, d_keep, d_tr)
        reduced = np.einsum('aibi->ab', reshaped)
        return DensityMatrix(reduced, check=False)


def apply_kraus(rho: DensityMatrix, kraus_ops: Sequence[np.ndarray]) -> DensityMatrix:
    out = np.zeros_like(rho.mat)
    for K in kraus_ops:
        out += K @ rho.mat @ K.conj().T
    return DensityMatrix(out, check=False)


# =============================================================================
# 2. SUBSYSTEM-REALIZED QUANTUM PRESHEAF (STRICT FUNCTORIALITY + FLABBINESS)
# =============================================================================
@dataclass(frozen=True)
class CausalPoset:
    """Strict finite poset (verified acyclic / antisymmetric!)."""
    nodes: Tuple[int, ...]
    covers: Tuple[Tuple[int, int], ...]  # Hasse covering edges a < b
    order: Dict[int, FrozenSet[int]]     # Transitive closure (strict: a -> {b : a < b})

    @staticmethod
    def from_edges(nodes: Sequence[int], edges: Sequence[Tuple[int, int]]) -> 'CausalPoset':
        node_set = set(nodes)
        adj: Dict[int, set[int]] = {u: set() for u in node_set}
        for u, v in edges:
            if u == v:
                raise ValueError('Self-loop violates strict causal order')
            adj[u].add(v)
        # Transitive closure + acyclicity check (fixes poset cycle violation!)
        reach: Dict[int, set[int]] = {u: set(adj[u]) for u in node_set}
        changed = True
        while changed:
            changed = False
            for u in node_set:
                add = set()
                for v in reach[u]:
                    add |= reach[v]
                if not add.issubset(reach[u]):
                    reach[u] |= add
                    changed = True
        for u in node_set:
            if u in reach[u]:
                raise ValueError(f'Directed cycle through {u} violates poset antisymmetry!')
        # Extract exact minimal Hasse covering edges
        covers: list[Tuple[int, int]] = []
        for u in sorted(node_set):
            for v in sorted(reach[u]):
                if not any(v in reach[w] for w in reach[u] if w != v):
                    covers.append((u, v))
        return CausalPoset(
            nodes=tuple(sorted(node_set)),
            covers=tuple(covers),
            order={u: frozenset(reach[u]) for u in node_set},
        )

    def precedes(self, a: int, b: int) -> bool:
        return a == b or b in self.order[a]


@dataclass
class SubsystemPresheaf:
    """Functorial quantum presheaf via monotone subsystem map S: N -> 2^U.

    Fixes Flaw 2 & Flaw 8:
      - Strict functoriality res_{b->a} o res_{c->b} == res_{c->a} holds identically.
      - Global Consistent Extension (flabbiness) holds on EVERY poset N.
    """
    poset: CausalPoset
    register_dims: Tuple[int, ...]
    subsystems: Dict[int, Tuple[int, ...]]  # sorted register indices per event
    states: Dict[int, DensityMatrix] = field(default_factory=dict)

    def __post_init__(self) -> None:
        for a, b in self.poset.covers:
            if not set(self.subsystems[a]).issubset(set(self.subsystems[b])):
                raise ValueError(f'Non-monotone subsystem map on edge ({a},{b})')

    def restriction(self, b: int, a: int) -> DensityMatrix:
        if not self.poset.precedes(a, b):
            raise ValueError(f'{a} does not precede {b}')
        rho_b = self.states[b]
        sub_b = self.subsystems[b]
        sub_a = self.subsystems[a]
        local_dims = [self.register_dims[r] for r in sub_b]
        keep_positions = [sub_b.index(r) for r in sub_a]
        return rho_b.partial_trace_subsystems(local_dims, keep_positions)

    def coboundary_defect(self) -> float:
        """HONESTLY RENAMED: Normalized 0-coboundary norm Delta_0(rho) = ||delta^0(rho)||_1 / (2|E_cov|).
        Measures deviation from a global section (H^0), NOT H^1!
        """
        if not self.poset.covers:
            return 0.0
        total = 0.0
        for a, b in self.poset.covers:
            res = self.restriction(b, a)
            total += res.trace_distance(self.states[a])
        return min(1.0, total / (2.0 * len(self.poset.covers)))

    def global_consistent_extension(self, target_node: int, sigma: DensityMatrix) -> 'SubsystemPresheaf':
        """Constructs the exact global consistent state (Delta_0 == 0) extending sigma at target_node.
        Used in Repaired Theorem 1R (1) => (2) proof!
        """
        n_regs = len(self.register_dims)
        sub_t = self.subsystems[target_node]
        comp_regs = [r for r in range(n_regs) if r not in sub_t]
        # Build Omega on registers ordered (sub_t + comp_regs), then permute to canonical order 0..n_regs-1
        if comp_regs:
            d_comp = int(np.prod([self.register_dims[r] for r in comp_regs]))
            omega_ordered = DensityMatrix.tensor(sigma, DensityMatrix.maximally_mixed(d_comp))
        else:
            omega_ordered = sigma
        order_regs = list(sub_t) + comp_regs
        # Permute axes of omega_ordered back to canonical register order [0, 1, ..., n_regs-1]
        dims_ordered = [self.register_dims[r] for r in order_regs]
        inv_perm = [order_regs.index(r) for r in range(n_regs)]
        tensor = omega_ordered.mat.reshape(dims_ordered + dims_ordered)
        full_perm = inv_perm + [n_regs + p for p in inv_perm]
        d_tot = int(np.prod(self.register_dims))
        omega = DensityMatrix(np.transpose(tensor, full_perm).reshape(d_tot, d_tot), check=False)
        new_states = {
            x: omega.partial_trace_subsystems(self.register_dims, self.subsystems[x])
            for x in self.poset.nodes
        }
        return SubsystemPresheaf(self.poset, self.register_dims, self.subsystems, new_states)


# =============================================================================
# 3. TRUE FIRST COHOMOLOGY H^1 (QUOTIENT NORM + CONTEXTUAL FRACTION CF)
# =============================================================================
def cech_h1_quotient_norm(
    nodes: Sequence[int],
    edges: Sequence[Tuple[int, int]],
    alpha_edges: Dict[Tuple[int, int], np.ndarray],
) -> float:
    """TRUE First Cohomology Quotient Norm for real/diagonal or vector-valued 1-cochains:
        H^1_quot(alpha) = (1 / (2|E|)) * inf_{phi in C^0} sum_{(a,b) in E} ||alpha_{a,b} - (phi_b - phi_a)||_1.

    Guaranteed:
      - H^1_quot == 0 IDENTICALLY on EVERY tree/forest (b_1 = 0), regardless of heterogeneity.
      - H^1_quot(delta^0(rho)) == 0 IDENTICALLY on ANY graph (exact coboundaries mod out to 0!).
      - H^1_quot > 0 IFF there exists a cycle with non-vanishing holonomy.

    Uses exact L1 linear programming over real/imaginary matrix entries (for Hermitian matrices
    sharing an eigenbasis or Frobenius/elementwise L1; for diagonal/commuting operators, exact
    Schatten 1-norm).
    """
    if not edges:
        return 0.0
    node_list = sorted(set(nodes))
    n_idx = {u: i for i, u in enumerate(node_list)}
    # Flatten each edge operator into real vector components (for diagonal Hermitian -> exact Schatten 1!)
    sample = next(iter(alpha_edges.values()))
    is_diag = sample.ndim == 2 and np.allclose(sample, np.diag(np.diag(sample)))
    vecs = {
        e: (np.diag(alpha_edges[e]).real if is_diag else np.concatenate([alpha_edges[e].real.ravel(), alpha_edges[e].imag.ravel()]))
        for e in edges
    }
    k_dim = len(next(iter(vecs.values())))
    n_nodes = len(node_list)
    n_edges = len(edges)

    # Solve componentwise exact L1 minimization: min_{phi, t} sum_{e} t_e s.t. -t_e <= alpha_e - (phi_b - phi_a) <= t_e
    total_l1 = 0.0
    for coord in range(k_dim):
        # Variables: [phi_0..phi_{N-1}, t_0..t_{E-1}]
        c = np.zeros(n_nodes + n_edges)
        c[n_nodes:] = 1.0
        A_ub = np.zeros((2 * n_edges, n_nodes + n_edges))
        b_ub = np.zeros(2 * n_edges)
        for ei, (a, b) in enumerate(edges):
            val = vecs[(a, b)][coord]
            # phi_a - phi_b - t_e <= -val   (i.e. val - (phi_b - phi_a) <= t_e)
            A_ub[2 * ei, n_idx[a]] = 1.0
            A_ub[2 * ei, n_idx[b]] = -1.0
            A_ub[2 * ei, n_nodes + ei] = -1.0
            b_ub[2 * ei] = -val
            # -phi_a + phi_b - t_e <= val   (i.e. -(val - (phi_b - phi_a)) <= t_e)
            A_ub[2 * ei + 1, n_idx[a]] = -1.0
            A_ub[2 * ei + 1, n_idx[b]] = 1.0
            A_ub[2 * ei + 1, n_nodes + ei] = -1.0
            b_ub[2 * ei + 1] = val
        bounds = [(None, None)] * n_nodes + [(0.0, None)] * n_edges
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method='highs')
        if not res.success:
            raise RuntimeError(f'LP failed: {res.message}')
        total_l1 += float(res.fun)
    return total_l1 / (2.0 * n_edges)


@dataclass(frozen=True)
class EmpiricalCoverModel:
    """Abramsky-Brandenburger empirical model over overlapping contexts."""
    variables: Tuple[str, ...]
    outcomes: Tuple[int, ...]
    contexts: Tuple[Tuple[str, ...], ...]
    distributions: Dict[Tuple[str, ...], Dict[Tuple[int, ...], float]]

    def pairwise_binding_consistency(self) -> Tuple[float, int]:
        """Checks delta^0_overlap == 0 (no-signalling / local sensory binding on overlaps).
        Returns (binding_quality in [0, 1], overlap_tear_count).
        """
        tears = 0
        total_overlaps = 0
        max_tv = 0.0
        for i, c1 in enumerate(self.contexts):
            for c2 in self.contexts[i + 1 :]:
                inter = tuple(v for v in c1 if v in c2)
                if not inter:
                    continue
                total_overlaps += 1
                m1 = self._marginal(c1, inter)
                m2 = self._marginal(c2, inter)
                tv = 0.5 * sum(abs(m1.get(k, 0.0) - m2.get(k, 0.0)) for k in set(m1) | set(m2))
                max_tv = max(max_tv, tv)
                if tv > 1e-7:
                    tears += 1
        if total_overlaps == 0:
            return 1.0, 0
        return max(0.0, 1.0 - max_tv), tears

    def _marginal(self, ctx: Tuple[str, ...], sub: Tuple[str, ...]) -> Dict[Tuple[int, ...], float]:
        idxs = [ctx.index(v) for v in sub]
        out: Dict[Tuple[int, ...], float] = {}
        for s, p in self.distributions[ctx].items():
            key = tuple(s[i] for i in idxs)
            out[key] = out.get(key, 0.0) + p
        return out

    def contextual_fraction(self) -> float:
        """Exact Abramsky-Brandenburger Contextual Fraction CF in [0, 1] via LP.
        CF == 0 iff a global classical section reproduces all local context distributions.
        CF > 0  iff genuine sheaf gluing obstruction (even with B == 1.0!).
        """
        var_idx = {v: i for i, v in enumerate(self.variables)}
        globals_list = list(product(self.outcomes, repeat=len(self.variables)))
        n_g = len(globals_list)
        rows = []
        rhs = []
        for ctx in self.contexts:
            c_idxs = [var_idx[v] for v in ctx]
            for s in product(self.outcomes, repeat=len(ctx)):
                row = [1.0 if tuple(g[i] for i in c_idxs) == s else 0.0 for g in globals_list]
                rows.append(row)
                rhs.append(self.distributions[ctx].get(s, 0.0))
        c = -np.ones(n_g)  # maximize sum(lambda_g)
        res = linprog(c, A_ub=np.array(rows), b_ub=np.array(rhs), bounds=[(0.0, None)] * n_g, method='highs')
        if not res.success:
            raise RuntimeError(f'CF LP failed: {res.message}')
        ncf = min(1.0, max(0.0, float(-res.fun)))
        return max(0.0, 1.0 - ncf)


def build_specker_3cycle(noise_eta: float = 0.0) -> EmpiricalCoverModel:
    """Depolarized Specker 3-cycle: exact B == 1.0 and analytic CF(eta) == max(0, 1 - 1.5*eta)."""
    ctxs = (('A', 'B'), ('B', 'C'), ('C', 'A'))
    p_same = 0.25 * noise_eta
    p_diff = 0.5 * (1.0 - noise_eta) + 0.25 * noise_eta
    dists = {c: {(0, 0): p_same, (1, 1): p_same, (0, 1): p_diff, (1, 0): p_diff} for c in ctxs}
    return EmpiricalCoverModel(('A', 'B', 'C'), (0, 1), ctxs, dists)


def build_chsh_quantum_cover(vis: float = 1.0) -> EmpiricalCoverModel:
    """CHSH 4-cycle for quantum singlet with visibility `vis` in [0, 1] (CF = max(0, vis*sqrt(2) - 1))."""
    # E00 = E01 = E10 = +vis/sqrt(2), E11 = -vis/sqrt(2)
    ctxs = (('A0', 'B0'), ('A0', 'B1'), ('A1', 'B0'), ('A1', 'B1'))
    corrs = {('A0', 'B0'): vis / math.sqrt(2), ('A0', 'B1'): vis / math.sqrt(2),
             ('A1', 'B0'): vis / math.sqrt(2), ('A1', 'B1'): -vis / math.sqrt(2)}
    dists = {}
    for c in ctxs:
        E = corrs[c]
        p_same = 0.25 * (1.0 + E)
        p_diff = 0.25 * (1.0 - E)
        dists[c] = {(0, 0): p_same, (1, 1): p_same, (0, 1): p_diff, (1, 0): p_diff}
    return EmpiricalCoverModel(('A0', 'A1', 'B0', 'B1'), (0, 1), ctxs, dists)


# =============================================================================
# 4. TRUE QUANTUM MUTUAL INFORMATION, FOLDED DYNAMICAL PHI_DYN, & KAN GAP
# =============================================================================
def quantum_mutual_information_mip(rho: DensityMatrix, dims: Sequence[int]) -> float:
    """Exact MIP Quantum Mutual Information: min_{A|B} [S(rho_A) + S(rho_B) - S(rho_AB)] >= 0."""
    n = len(dims)
    if n < 2:
        return 0.0
    s_all = rho.von_neumann_entropy()
    best = float('inf')
    for r in range(1, n // 2 + 1):
        for part_a in combinations(range(n), r):
            if r * 2 == n and part_a[0] != 0:
                continue
            part_b = tuple(i for i in range(n) if i not in part_a)
            s_a = rho.partial_trace_subsystems(dims, part_a).von_neumann_entropy()
            s_b = rho.partial_trace_subsystems(dims, part_b).von_neumann_entropy()
            best = min(best, max(0.0, s_a + s_b - s_all))
    return float(best)


@dataclass
class FoldedMarkovNetwork:
    """Genuine folded discrete-time neural mechanism (supports REAL directed feedback cycles!).
    Fixes Flaw 3 (build_recurrent == build_feedforward) & addresses Unfolding Argument.
    """
    n_nodes: int
    transition_fn: Callable[[Tuple[int, ...]], Tuple[float, ...]]  # state -> prob(node_i == 1 at t+1)

    def joint_table(self) -> Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], float]:
        """Joint distribution P(X_t, X_{t+1}) under uniform maximum-entropy intervention on X_t."""
        states = list(product((0, 1), repeat=self.n_nodes))
        p_x = 1.0 / len(states)
        joint: Dict[Tuple[Tuple[int, ...], Tuple[int, ...]], float] = {}
        for x in states:
            probs = self.transition_fn(x)
            for y in states:
                py = 1.0
                for i, yi in enumerate(y):
                    py *= probs[i] if yi == 1 else (1.0 - probs[i])
                if py > 0.0:
                    joint[(x, y)] = p_x * py
        return joint

    def bidirectional_phi_dyn(self) -> float:
        """Bidirectional causal MIP: min_{A|B} min(I(X_t^A; X_{t+1}^B | X_t^B), I(X_t^B; X_{t+1}^A | X_t^A)).
        Provably 0.0 on EVERY purely feedforward network (regardless of width!), > 0 on recurrent loops,
        and 0.0 globally on split-brain (while > 0 inside each hemisphere).
        """
        if self.n_nodes < 2:
            return 0.0
        joint = self.joint_table()

        def cond_mi(src: Tuple[int, ...], tgt: Tuple[int, ...]) -> float:
            # I(X_t^src ; X_{t+1}^tgt | X_t^tgt)
            p_xyz: Dict[Tuple, float] = {}
            p_xz: Dict[Tuple, float] = {}
            p_yz: Dict[Tuple, float] = {}
            p_z: Dict[Tuple, float] = {}
            for (x, y), p in joint.items():
                xs = tuple(x[i] for i in src)
                yt = tuple(y[i] for i in tgt)
                zt = tuple(x[i] for i in tgt)
                p_xyz[(xs, yt, zt)] = p_xyz.get((xs, yt, zt), 0.0) + p
                p_xz[(xs, zt)] = p_xz.get((xs, zt), 0.0) + p
                p_yz[(yt, zt)] = p_yz.get((yt, zt), 0.0) + p
                p_z[zt] = p_z.get(zt, 0.0) + p
            mi = 0.0
            for (xs, yt, zt), p in p_xyz.items():
                if p > 1e-15:
                    mi += p * math.log2((p * p_z[zt]) / (p_xz[(xs, zt)] * p_yz[(yt, zt)]))
            return max(0.0, mi)

        best = float('inf')
        for r in range(1, self.n_nodes // 2 + 1):
            for part_a in combinations(range(self.n_nodes), r):
                if r * 2 == self.n_nodes and part_a[0] != 0:
                    continue
                part_b = tuple(i for i in range(self.n_nodes) if i not in part_a)
                ab = cond_mi(part_a, part_b)
                ba = cond_mi(part_b, part_a)
                best = min(best, min(ab, ba))
        return float(best)


def kan_extension_gap_poset(
    poset: CausalPoset,
    values: Dict[int, float],
    partition: Dict[int, int],
) -> float:
    """Exact finite Left & Right Kan Extension sandwich width for D: (N, <=) -> (R, <=) along K: N -> N/P."""
    blocks = sorted(set(partition.values()))
    # Quotient preorder on blocks: b1 <= b2 iff exists x in b1, y in b2 with x <= y
    block_reach: Dict[int, set[int]] = {b: {b} for b in blocks}
    for x in poset.nodes:
        for y in poset.nodes:
            if poset.precedes(x, y):
                block_reach[partition[x]].add(partition[y])
    # Transitive closure of block_reach
    changed = True
    while changed:
        changed = False
        for b in blocks:
            add = set()
            for b2 in block_reach[b]:
                add |= block_reach[b2]
            if not add.issubset(block_reach[b]):
                block_reach[b] |= add
                changed = True
    lan = {b: max(values[x] for x in poset.nodes if b in block_reach[partition[x]]) for b in blocks}
    ran = {b: min(values[x] for x in poset.nodes if partition[x] in block_reach[b]) for b in blocks}
    return sum(abs(lan[partition[x]] - ran[partition[x]]) for x in poset.nodes) / len(poset.nodes)


# =============================================================================
# 5. PHYSICALLY VALID DECOHERENCE FUNCTIONAL (FIXED -- NON-TAUTOLOGICAL)
# =============================================================================
class PhysicalDecoherenceFunctional:
    """True Gell-Mann-Hartle / Sorkin decoherence functional D(a, b) = Tr(C_b rho_0 C_a^dag).
    Genuinely uses initial_state and Kraus/history class operators C_a (sum_a C_a = I).
    """
    def __init__(self, initial_state: DensityMatrix, class_ops: Dict[str, np.ndarray]) -> None:
        self.rho0 = initial_state
        self.ops = class_ops

    def evaluate(self, a: str, b: str) -> complex:
        return complex(np.trace(self.ops[b] @ self.rho0.mat @ self.ops[a].conj().T))

    def measure(self, subset: Sequence[str], cubic_perturbation: float = 0.0) -> float:
        """Quantum measure mu(A) = sum_{a,b in A} D(a, b) (+ optional non-bilinear cubic test term)."""
        val = sum(self.evaluate(a, b) for a in subset for b in subset).real
        if cubic_perturbation != 0.0 and len(subset) == 3:
            val += cubic_perturbation
        return float(val)

    def sorkin_i3(self, a: str, b: str, c: str, cubic_perturbation: float = 0.0) -> float:
        m = lambda sub: self.measure(sub, cubic_perturbation=cubic_perturbation)
        return m([a, b, c]) - m([a, b]) - m([a, c]) - m([b, c]) + m([a]) + m([b]) + m([c])


# =============================================================================
# 6. LAW-VERIFIED STORE & CAUSAL-COFREE COMONADS (ACTUALLY IMPLEMENTED)
# =============================================================================
S_T = TypeVar('S_T')
A_T = TypeVar('A_T')
B_T = TypeVar('B_T')


@dataclass(frozen=True)
class Store(Generic[S_T, A_T]):
    """Store comonad modeling attentional viewpoint / indexical focus."""
    peek: Callable[[S_T], A_T]
    pos: S_T

    def extract(self) -> A_T:
        return self.peek(self.pos)

    def seek(self, new_pos: S_T) -> 'Store[S_T, A_T]':
        return Store(self.peek, new_pos)

    def extend(self, f: Callable[['Store[S_T, A_T]'], B_T]) -> 'Store[S_T, B_T]':
        return Store(lambda s: f(Store(self.peek, s)), self.pos)

    def duplicate(self) -> 'Store[S_T, Store[S_T, A_T]]':
        return self.extend(lambda w: w)


@dataclass(frozen=True)
class CausalCofree(Generic[A_T]):
    """Cofree comonad over causal pasts (Husserlian retention tree)."""
    head: A_T
    past: Tuple['CausalCofree[A_T]', ...]

    def extract(self) -> A_T:
        return self.head

    def extend(self, f: Callable[['CausalCofree[A_T]'], B_T]) -> 'CausalCofree[B_T]':
        return CausalCofree(f(self), tuple(p.extend(f) for p in self.past))

    def duplicate(self) -> 'CausalCofree[CausalCofree[A_T]]':
        return self.extend(lambda w: w)


# =============================================================================
# 7. AUTOMATED ADVERSARIAL RED-TEAM & VERIFICATION SUITE
# =============================================================================
def run_adversarial_redteam() -> None:
    # TEST 1: CNOT counterexample to h1_monotonicity_theorem Lemma 1 + Repaired Theorem 1R
    diamond = CausalPoset.from_edges([0, 1, 2, 3], [(0, 1), (0, 2), (1, 3), (2, 3)])
    sub_map = {0: (0,), 1: (0, 1), 2: (0, 2), 3: (0, 1, 2)}
    qp_base = SubsystemPresheaf(diamond, (2, 2, 2), sub_map)
    # CNOT controlled on reg 1 (env), target reg 0 (past)
    CNOT_10 = np.array([[1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0]], dtype=complex)
    # On Lemma 1 hardcoded |00>, CNOT does nothing (zero violation!):
    rho00 = DensityMatrix.pure([1, 0, 0, 0])
    qp00 = qp_base.global_consistent_extension(1, rho00)
    assert qp00.coboundary_defect() < 1e-12
    after00 = apply_kraus(qp00.states[1], [CNOT_10])
    assert after00.partial_trace_subsystems((2, 2), [0]).trace_distance(qp00.states[0]) < 1e-12
    # On Repaired witness |01>, global extension has Delta_0 == 0 BEFORE and > 0 AFTER:
    rho01 = DensityMatrix.pure([0, 1, 0, 0])
    qp01 = qp_base.global_consistent_extension(1, rho01)
    assert qp01.coboundary_defect() < 1e-12
    qp01_after = SubsystemPresheaf(diamond, (2, 2, 2), sub_map, dict(qp01.states))
    qp01_after.states[1] = apply_kraus(qp01.states[1], [CNOT_10])
    # Recomputed exactly: TWO edges change. Edge (0,1): res(new rho_1) = |1><1|
    # vs rho_0 = |0><0| (trace distance 2). Edge (1,3): res(rho_3) is still the
    # old rho_1 = |01><01| vs the new rho_1 = |11><11| (trace distance 2).
    # Defect = (2 + 2) / (2 * 4) = 0.5 exactly. (The originally supplied
    # comment claimed 0.25, counting only edge (0,1); corrected 2026-12-27.)
    assert abs(qp01_after.coboundary_defect() - 0.5) < 1e-9
    print('PASS Test 1: CNOT refutes Lemma 1 fixed |00>, Repaired Global Extension proves Theorem 1R.')

    # TEST 2: True H^1 quotient norm vanishes on trees AND exact 0-coboundaries, >0 on twisted 3-cycle
    Z = np.diag([1.0, -1.0])
    O = np.zeros((2, 2))
    # 2a. Exact 0-coboundary on 3-cycle (refutes retracted paper §6.1!)
    ra = np.array([[0.9, 0.1], [0.1, 0.1]])
    rb = np.array([[0.5, 0.3], [0.3, 0.5]])
    rc = np.array([[0.7, 0.0], [0.0, 0.3]])
    h1_exact = cech_h1_quotient_norm([0, 1, 2], [(0, 1), (1, 2), (2, 0)], {(0, 1): rb - ra, (1, 2): rc - rb, (2, 0): ra - rc})
    assert h1_exact < 1e-9
    # 2b. Non-exact twisted 3-cycle vs broken chain
    h1_loop = cech_h1_quotient_norm([0, 1, 2], [(0, 1), (1, 2), (2, 0)], {(0, 1): Z, (1, 2): O, (2, 0): O})
    h1_tree = cech_h1_quotient_norm([0, 1, 2], [(0, 1), (1, 2)], {(0, 1): Z, (1, 2): O})
    assert abs(h1_loop - 1.0 / 3.0) < 1e-7 and h1_tree < 1e-9
    print(f'PASS Test 2: H^1_quot(exact)={h1_exact:.1e}, H^1_quot(twisted loop)={h1_loop:.4f}, H^1_quot(chain)={h1_tree:.1e}.')

    # TEST 3: Specker 3-cycle exact anesthesia phase transition CF(eta) = max(0, 1 - 1.5*eta) with Binding == 1.0!
    for eta in (0.0, 0.2, 0.4, 2.0 / 3.0, 0.8, 1.0):
        m = build_specker_3cycle(eta)
        bind, tears = m.pairwise_binding_consistency()
        cf = m.contextual_fraction()
        expected = max(0.0, 1.0 - 1.5 * eta)
        assert abs(bind - 1.0) < 1e-9 and tears == 0
        assert abs(cf - expected) < 1e-6, f'eta={eta}: got {cf}, expected {expected}'
    chsh_q = build_chsh_quantum_cover(1.0)
    assert abs(chsh_q.contextual_fraction() - (math.sqrt(2) - 1.0)) < 1e-6
    print('PASS Test 3: Specker 3-cycle exact Binding=1.0 & sharp CF(eta)=max(0, 1-1.5*eta) + CHSH CF=sqrt(2)-1.')

    # TEST 4: Fixed QMI (product == 0, Bell == 2.0) & Bidirectional Phi_dyn (FF == 0, Recurrent > 0, Split == 0)
    prod_state = DensityMatrix.pure([0, 1, 0, 0])  # |01>
    bell_state = DensityMatrix.pure([1 / math.sqrt(2), 0, 0, 1 / math.sqrt(2)])  # |Phi+>
    assert quantum_mutual_information_mip(prod_state, (2, 2)) < 1e-9
    assert abs(quantum_mutual_information_mip(bell_state, (2, 2)) - 2.0) < 1e-7
    # Feedforward 3-node (0 -> 1, 0 -> 2, 1 -> 2): strictly Phi_dyn == 0!
    ff_net = FoldedMarkovNetwork(3, lambda x: (0.5, 0.9 if x[0] else 0.1, 0.9 if (x[0] ^ x[1]) else 0.1))
    # Recurrent 3-node ring (0 -> 1 -> 2 -> 0): strictly Phi_dyn > 0!
    rec_net = FoldedMarkovNetwork(3, lambda x: (0.9 if x[2] else 0.1, 0.9 if x[0] else 0.1, 0.9 if x[1] else 0.1))
    # Split-brain (0 <-> 1) disjoint (2 <-> 3): global Phi_dyn == 0, each hemisphere > 0!
    split_net = FoldedMarkovNetwork(4, lambda x: (0.9 if x[1] else 0.1, 0.9 if x[0] else 0.1, 0.9 if x[3] else 0.1, 0.9 if x[2] else 0.1))
    assert ff_net.bidirectional_phi_dyn() < 1e-9
    assert rec_net.bidirectional_phi_dyn() > 0.4
    assert split_net.bidirectional_phi_dyn() < 1e-9
    print('PASS Test 4: QMI(product)=0, QMI(Bell)=2.0, Phi_dyn(FF)=0, Phi_dyn(Recurrent)>0, Phi_dyn(Split)=0.')

    # TEST 5: Non-tautological DecoherenceFunctional (I_3 == 0 bilinear, I_3 != 0 under cubic perturbation)
    P0 = np.diag([1.0, 0.0, 0.0])
    P1 = np.diag([0.0, 1.0, 0.0])
    P2 = np.diag([0.0, 0.0, 1.0])
    psi = DensityMatrix.pure([1, 1, 1])
    df = PhysicalDecoherenceFunctional(psi, {'0': P0, '1': P1, '2': P2})
    assert abs(df.sorkin_i3('0', '1', '2', cubic_perturbation=0.0)) < 1e-12
    assert abs(df.sorkin_i3('0', '1', '2', cubic_perturbation=0.05) - 0.05) < 1e-12
    print('PASS Test 5: Physical DecoherenceFunctional uses rho0 and detects non-bilinear I_3 != 0.')

    # TEST 6: Comonad laws for Store and CausalCofree
    st = Store(lambda i: i * 10, 2)
    assert st.duplicate().extract().extract() == st.extract()
    assert st.extend(lambda w: w.extract()).extract() == st.extract()
    tree = CausalCofree(3, (CausalCofree(1, ()), CausalCofree(2, (CausalCofree(0, ()),))))
    assert tree.duplicate().extract() == tree
    assert tree.extend(lambda w: w.extract()) == tree
    print('PASS Test 6: Store and CausalCofree satisfy comonad laws.')
    print('ALL 6 ADVERSARIAL RED-TEAM SUITES PASSED.')


if __name__ == '__main__':
    run_adversarial_redteam()
