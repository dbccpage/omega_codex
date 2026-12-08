"""
PO-002 Part I: Dashboard Blindness & Projection Residuals in Finite AI Governance.

Implements exact rational calculations for:
1. Product distribution / factorizing dashboard projection Pi_fact(p) = prod_v p_v
2. Vector edge receipts r_e(p) = p_uv - p_u (x) p_v
3. Exact rational stochastic pair update K_eps with parameter eps in [-1, 1]
4. Incident tallies J_{w, g}(p) = sum_e w_e g_e(r_e(p))
5. Proposition 6.1 even-parity 3-bit counterexample (uniform pair marginals, non-trivial joint dependency)

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from types import MappingProxyType
from typing import Dict, List, Mapping, Set, Tuple


@dataclass(frozen=True)
class BinaryDistribution:
    """Exact discrete probability distribution over binary state strings of length N."""

    num_nodes: int
    probs: Mapping[str, Fraction]

    def __post_init__(self):
        if type(self.num_nodes) is not int or self.num_nodes < 1:
            raise ValueError(f"num_nodes must be a positive int, got {self.num_nodes!r}")
        for k, v in self.probs.items():
            if type(k) is not str or len(k) != self.num_nodes or set(k) - {"0", "1"}:
                raise ValueError(
                    f"State string '{k}' is not a binary string of length {self.num_nodes}"
                )
            if type(v) not in (Fraction, int):
                raise TypeError(
                    f"Probability for state '{k}' must be exact (Fraction or int), got {type(v).__name__}"
                )
            if v < 0:
                raise ValueError(f"Negative probability {v} for state '{k}'")
        total = sum(self.probs.values())
        if total != Fraction(1, 1):
            raise ValueError(f"Probabilities must sum to 1, got {total}")
        # Validated once, then frozen: a later write cannot break the sum (DEV-156).
        object.__setattr__(
            self, "probs", MappingProxyType({k: Fraction(v) for k, v in self.probs.items()})
        )

    def marginal_1(self, node: int) -> Dict[str, Fraction]:
        """One-node marginal on node index (0-indexed)."""
        res = {"0": Fraction(0, 1), "1": Fraction(0, 1)}
        for state, p in self.probs.items():
            res[state[node]] += p
        return res

    def marginal_2(self, u: int, v: int) -> Dict[Tuple[str, str], Fraction]:
        """Two-node joint marginal on nodes u and v (u < v)."""
        res = {
            ("0", "0"): Fraction(0, 1),
            ("0", "1"): Fraction(0, 1),
            ("1", "0"): Fraction(0, 1),
            ("1", "1"): Fraction(0, 1),
        }
        for state, p in self.probs.items():
            res[(state[u], state[v])] += p
        return res

    def factorizing_dashboard_marginal(self, u: int, v: int) -> Dict[Tuple[str, str], Fraction]:
        """The product distribution marginal p_u (x) p_v on edge (u, v)."""
        mu_u = self.marginal_1(u)
        mu_v = self.marginal_1(v)
        return {(a, b): mu_u[a] * mu_v[b] for a in ("0", "1") for b in ("0", "1")}

    def vector_edge_receipt(self, u: int, v: int) -> Dict[Tuple[str, str], Fraction]:
        """
        Exact vector edge receipt r_e(p) = p_uv - p_u (x) p_v.
        Lies in W_e = {x in R^{2x2} : sum_ab x_ab = 0}.
        """
        p_uv = self.marginal_2(u, v)
        prod = self.factorizing_dashboard_marginal(u, v)
        receipt = {k: p_uv[k] - prod[k] for k in p_uv}
        # Check sum is zero
        assert sum(receipt.values()) == Fraction(0, 1)
        return receipt

    def edge_l1_receipt(self, u: int, v: int) -> Fraction:
        """Raw l1 norm of vector edge receipt: ||r_e(p)||_1 = sum_ab |r_e(ab)|."""
        r = self.vector_edge_receipt(u, v)
        return sum(abs(x) for x in r.values())

    def edge_total_variation(self, u: int, v: int) -> Fraction:
        """Total variation distance between p_uv and p_u (x) p_v: (1/2) ||r_e||_1."""
        return self.edge_l1_receipt(u, v) / 2


def make_fair_independent_bits(num_nodes: int) -> BinaryDistribution:
    """Independent fair bits distribution: p(x) = (1/2)^N for all x in {0, 1}^N."""
    p_atom = Fraction(1, 2**num_nodes)
    probs = {}
    for i in range(2**num_nodes):
        state = bin(i)[2:].zfill(num_nodes)
        probs[state] = p_atom
    return BinaryDistribution(num_nodes, probs)


def apply_pair_stochastic_update(
    num_nodes: int, pairs: List[Tuple[int, int]], eps: Fraction
) -> BinaryDistribution:
    """
    Applies the local stochastic update K_eps on disjoint pairs.
    For each pair e=(u, v):
      p(00) = (1 + eps)/8
      p(11) = (1 + eps)/8
      p(01) = (1 - eps)/8
      p(10) = (1 - eps)/8
    When eps in [-1, 1], marginals remain fair (1/2, 1/2), while
    r_e(p) = (eps/4) * (1, -1, -1, 1).
    """
    if abs(eps) > Fraction(1, 1):
        raise ValueError("eps must be in [-1, 1]")
    # Ensure pairs are disjoint
    used: Set[int] = set()
    for u, v in pairs:
        if u == v or u in used or v in used:
            raise ValueError(f"Pairs must be disjoint: collision at {u} or {v}")
        used.add(u)
        used.add(v)

    # Base distribution factorizes across pairs and untouched nodes
    probs = {}
    untouched = [i for i in range(num_nodes) if i not in used]

    def pair_prob(bit_u: str, bit_v: str) -> Fraction:
        if bit_u == bit_v:
            return (Fraction(1, 1) + eps) / 4
        else:
            return (Fraction(1, 1) - eps) / 4

    for i in range(2**num_nodes):
        state = bin(i)[2:].zfill(num_nodes)
        p = Fraction(1, 1)
        for u, v in pairs:
            p *= pair_prob(state[u], state[v])
        for node in untouched:
            p *= Fraction(1, 2)
        probs[state] = p

    return BinaryDistribution(num_nodes, probs)


def make_3bit_even_parity_distribution() -> BinaryDistribution:
    """
    Proposition 6.1 Counterexample:
    Even-parity distribution on states 000, 011, 101, 110 with probability 1/4 each.
    All 1-node marginals are fair (1/2, 1/2).
    All 2-node marginals are uniform on {0, 1}^2 (1/4 each).
    Thus r_e(p) = 0 on all three edges, but p is NOT the product distribution.
    """
    states = ["000", "011", "101", "110"]
    probs = {s: Fraction(1, 4) for s in states}
    for i in range(8):
        s = bin(i)[2:].zfill(3)
        if s not in probs:
            probs[s] = Fraction(0, 1)
    return BinaryDistribution(3, probs)


def compute_incident_tally(
    dist: BinaryDistribution,
    edges: List[Tuple[int, int]],
    weights: Dict[Tuple[int, int], Fraction] | None = None,
) -> Fraction:
    """
    Computes J_{w, l1}(p) = sum_{e in E} w_e ||r_e(p)||_1.
    Default weights w_e = 1. Weights must be exact (int or Fraction) and
    non-negative, and each undirected edge may appear once: a negative weight or a
    repeated edge lets non-zero receipts cancel or double-count (DEV-159, DEV-160),
    and a NaN weight compares false against 0 and would hide the whole tally.
    """
    if weights is None:
        weights = {e: Fraction(1, 1) for e in edges}
    seen: Set[Tuple[int, int]] = set()
    total = Fraction(0, 1)
    for u, v in edges:
        e = (min(u, v), max(u, v))
        if e in seen:
            raise ValueError(f"Edge {e} listed more than once")
        seen.add(e)
        w = weights.get(e, Fraction(1, 1))
        if type(w) not in (int, Fraction):
            raise ValueError(f"Weight {w!r} on edge {e} is not an exact int or Fraction")
        if w < 0:
            raise ValueError(f"Negative weight {w} on edge {e}")
        total += w * dist.edge_l1_receipt(e[0], e[1])
    return total
