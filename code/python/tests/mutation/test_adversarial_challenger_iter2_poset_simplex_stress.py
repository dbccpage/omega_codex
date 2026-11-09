"""Milestone 5 Iteration 2 Adversarial Challenger 2 Stress Harness.

Role: Empirical Challenger 2
Scope:
1. Adversarially stress test causal poset swaps in wdp.genesis_bridges.causal_poset_swaps:
   - Causal chains e1 < e2 < ... < ek: verify transitivity is_incomparable(e1, ek) is False.
   - Reflexivity: is_incomparable(e, e) is False.
   - Diamond wings, N-wing diamonds, and disjoint DAG components: is_incomparable is True.
   - Poset acyclicity invariant: permitted swaps never induce directed cycles in precedence DAG.
   - Swap diamond zero price curl and star-shaped simple connectivity.
2. Adversarially stress test exact rational linear programming in wdp.standalone_calculi.dual_witness_lps:
   - Genuine two-phase simplex tableau with Bland's rule over Fraction.
   - Strictly infeasible LPs: must return Refused(RefusalCode.SCOPE_VIOLATION).
   - Strictly unbounded LPs: must return Refused(RefusalCode.UNBOUNDED).
   - Over-constrained systems (m > n): exact dual certificate with zero duality gap.
   - Degenerate & cycling tableaus (Beale's LP): Bland's rule prevents cycling.
   - Redundant constraints (rank(A) < m), homogeneous systems (b=0), zero cost (c=0).
   - Randomized solvable LPs over Q: zero duality gap c^T x* = b^T y* and complementary slackness.
   - Fail-closed type and dimension firewalls.

AuthorityEffect: None; exact rational arithmetic and claim hygiene.
"""

from __future__ import annotations

from fractions import Fraction
import random
import pytest

from wdp.core import (
    Accepted,
    Outcome,
    RefusalCode,
    Refused,
)
from wdp.genesis_bridges.causal_poset_swaps import (
    CausalSwapSystem,
    verify_swap_diamond,
    check_star_shaped_simple_connectivity,
)
from wdp.standalone_calculi.dual_witness_lps import (
    solve_exact_primal_dual_lp,
    verify_dual_witness_certificate,
    DualWitnessCertificate,
)


# =====================================================================
# 1. Causal Poset Swaps: Transitivity on Long Chains
# =====================================================================

def test_adversarial_poset_chains_transitivity():
    """Verify transitivity of causal precedence across chains up to length 100."""
    chain_lengths = [3, 5, 10, 25, 50, 100]
    for k in chain_lengths:
        events = tuple(f"e{i}" for i in range(k))
        precedences = tuple((f"e{i}", f"e{i+1}") for i in range(k - 1))
        sys_chain = CausalSwapSystem(events=events, precedences=precedences)

        # Immediate edges
        for i in range(k - 1):
            assert sys_chain.is_incomparable(f"e{i}", f"e{i+1}") is False
            assert sys_chain.is_incomparable(f"e{i+1}", f"e{i}") is False

        # Arbitrary transitive leaps
        for i in range(k):
            for j in range(i + 1, k):
                assert sys_chain.is_incomparable(f"e{i}", f"e{j}") is False, (
                    f"Chain k={k}: e{i} < e{j} falsely reported as incomparable"
                )
                assert sys_chain.is_incomparable(f"e{j}", f"e{i}") is False

        # End-to-end transitivity: e0 < e_{k-1}
        assert sys_chain.is_incomparable("e0", f"e{k-1}") is False
        assert sys_chain.is_incomparable(f"e{k-1}", "e0") is False


# =====================================================================
# 2. Causal Poset Swaps: Reflexivity
# =====================================================================

def test_adversarial_poset_reflexivity():
    """Verify reflexivity: any element is comparable to itself (e <= e)."""
    events = ("alpha", "beta", "gamma", "delta")
    precedences = (("alpha", "beta"), ("beta", "gamma"))
    sys_refl = CausalSwapSystem(events=events, precedences=precedences)

    for e in events:
        assert sys_refl.is_incomparable(e, e) is False, f"Reflexivity failed for {e}"

    # Singleton poset
    sys_single = CausalSwapSystem(events=("singleton",), precedences=())
    assert sys_single.is_incomparable("singleton", "singleton") is False

    # Event not in events tuple
    assert sys_single.is_incomparable("unknown", "unknown") is False


# =====================================================================
# 3. Causal Poset Swaps: Diamond Wings and Disjoint DAGs
# =====================================================================

def test_adversarial_poset_diamond_wings_and_disjoint_dags():
    """Verify genuine incomparability on diamond wings and disjoint components."""
    # 1. Canonical diamond: u -> v1 -> w and u -> v2 -> w
    sys_diamond = CausalSwapSystem(
        events=("u", "v1", "v2", "w"),
        precedences=(("u", "v1"), ("v1", "w"), ("u", "v2"), ("v2", "w")),
    )
    # Wings are incomparable
    assert sys_diamond.is_incomparable("v1", "v2") is True
    assert sys_diamond.is_incomparable("v2", "v1") is True
    # Non-wings are comparable
    assert sys_diamond.is_incomparable("u", "w") is False
    assert sys_diamond.is_incomparable("u", "v1") is False
    assert sys_diamond.is_incomparable("u", "v2") is False
    assert sys_diamond.is_incomparable("v1", "w") is False
    assert sys_diamond.is_incomparable("v2", "w") is False

    # 2. Wide N-wing diamond (N=10 wings)
    N = 10
    wings = [f"w_{i}" for i in range(N)]
    all_events = ("source",) + tuple(wings) + ("sink",)
    precs = tuple(("source", w) for w in wings) + tuple((w, "sink") for w in wings)
    sys_wide = CausalSwapSystem(events=all_events, precedences=precs)

    for i in range(N):
        for j in range(i + 1, N):
            assert sys_wide.is_incomparable(wings[i], wings[j]) is True
            assert sys_wide.is_incomparable(wings[j], wings[i]) is True
        assert sys_wide.is_incomparable("source", wings[i]) is False
        assert sys_wide.is_incomparable(wings[i], "sink") is False
    assert sys_wide.is_incomparable("source", "sink") is False

    # 3. Disjoint DAG components
    c1 = [f"c1_{i}" for i in range(5)]
    c2 = [f"c2_{i}" for i in range(5)]
    precs_disjoint = (
        tuple((c1[i], c1[i+1]) for i in range(4)) +
        tuple((c2[i], c2[i+1]) for i in range(4))
    )
    sys_disjoint = CausalSwapSystem(events=tuple(c1 + c2), precedences=precs_disjoint)
    for x in c1:
        for y in c2:
            assert sys_disjoint.is_incomparable(x, y) is True
            assert sys_disjoint.is_incomparable(y, x) is True

    # 4. Antichain of 15 completely disconnected elements
    antichain = [f"a_{i}" for i in range(15)]
    sys_anti = CausalSwapSystem(events=tuple(antichain), precedences=())
    for i in range(15):
        for j in range(15):
            if i == j:
                assert sys_anti.is_incomparable(antichain[i], antichain[j]) is False
            else:
                assert sys_anti.is_incomparable(antichain[i], antichain[j]) is True


# =====================================================================
# 4. Causal Poset Swaps: Poset Acyclicity Invariant Under Permitted Swaps
# =====================================================================

def test_adversarial_poset_acyclicity_invariant_under_swaps():
    """Verify that permitted swaps (between incomparable events) NEVER induce directed cycles."""
    def is_dag_acyclic(num_nodes: int, edge_list: list[tuple[int, int]]) -> bool:
        in_degree = [0] * num_nodes
        adj: dict[int, list[int]] = {i: [] for i in range(num_nodes)}
        for u, v in edge_list:
            adj[u].append(v)
            in_degree[v] += 1
        queue = [i for i in range(num_nodes) if in_degree[i] == 0]
        visited_count = 0
        while queue:
            curr = queue.pop(0)
            visited_count += 1
            for nxt in adj[curr]:
                in_degree[nxt] -= 1
                if in_degree[nxt] == 0:
                    queue.append(nxt)
        return visited_count == num_nodes

    rng = random.Random(42)
    for trial in range(50):
        n_nodes = rng.randint(5, 12)
        node_names = [f"v{i}" for i in range(n_nodes)]
        # Generate random DAG (edges only i -> j where i < j)
        edges = []
        for i in range(n_nodes):
            for j in range(i + 1, n_nodes):
                if rng.random() < 0.35:
                    edges.append((i, j))

        str_precs = tuple((node_names[u], node_names[v]) for u, v in edges)
        sys_dag = CausalSwapSystem(events=tuple(node_names), precedences=str_precs)

        for i in range(n_nodes):
            for j in range(n_nodes):
                if i == j:
                    continue
                u_str, v_str = node_names[i], node_names[j]
                incomp = sys_dag.is_incomparable(u_str, v_str)

                if incomp:
                    # Incomparable: adding edge i -> j MUST preserve acyclicity
                    assert is_dag_acyclic(n_nodes, edges + [(i, j)]) is True, (
                        f"Trial {trial}: Incomparable swap ({u_str}, {v_str}) induced a cycle!"
                    )
                else:
                    # Comparable: if u can reach v, reversing (v -> u) MUST induce a cycle
                    if sys_dag.can_reach(u_str, v_str):
                        assert is_dag_acyclic(n_nodes, edges + [(j, i)]) is False, (
                            f"Trial {trial}: Comparable reversal ({v_str} -> {u_str}) did not cycle!"
                        )


# =====================================================================
# 5. Causal Poset Swaps: Diamond Price Curl and Connectivity
# =====================================================================

def test_adversarial_poset_swap_diamond_price_curl_and_connectivity():
    """Verify price curl verification and star-shaped simple connectivity."""
    # 1. Balanced diamond (zero curl)
    good_receipt = {
        "p_uv1": Fraction(1, 2),
        "p_v1w": Fraction(1, 3),
        "p_uv2": Fraction(1, 3),
        "p_v2w": Fraction(1, 2),
    }
    res_good = verify_swap_diamond(good_receipt)
    assert res_good.is_ok and res_good.value is True

    # 2. Tampered price curl
    bad_receipt = {
        "p_uv1": Fraction(1, 1),
        "p_v1w": Fraction(0, 1),
        "p_uv2": Fraction(1, 1),
        "p_v2w": Fraction(1, 1),
    }
    res_bad = verify_swap_diamond(bad_receipt)
    assert not res_bad.is_ok
    assert res_bad.code == RefusalCode.CERTIFICATE_MISMATCH
    assert "Non-zero price curl" in res_bad.message

    # 3. Float injection
    res_float = verify_swap_diamond({"p_uv1": 0.5, "p_v1w": 1, "p_uv2": 1, "p_v2w": 0.5})
    assert not res_float.is_ok
    assert res_float.code == RefusalCode.INVALID_INPUT

    # 4. Star-shaped simple connectivity
    assert check_star_shaped_simple_connectivity({"prefix_closed": True, "pi1_trivial": True}).is_ok
    res_np = check_star_shaped_simple_connectivity({"prefix_closed": False, "pi1_trivial": True})
    assert not res_np.is_ok and res_np.code == RefusalCode.CERTIFICATE_MISMATCH
    res_pi = check_star_shaped_simple_connectivity({"prefix_closed": True, "pi1_trivial": False})
    assert not res_pi.is_ok and res_pi.code == RefusalCode.CERTIFICATE_MISMATCH


# =====================================================================
# 6. Simplex LP: Strictly Infeasible LPs (Must Return SCOPE_VIOLATION)
# =====================================================================

def test_adversarial_simplex_strictly_infeasible_scope_violation():
    """Verify that strictly infeasible LPs are refused with SCOPE_VIOLATION, never UNBOUNDED."""
    infeasible_cases = [
        ([1, 1], [[1, 1]], [-1], "x1 + x2 = -1 with x >= 0"),
        ([1, 1], [[1, 1], [1, 1]], [1, 2], "Parallel inconsistent hyperplanes"),
        ([1, 1], [[1, -1], [1, -1]], [2, -2], "Opposite sign inconsistent constraints"),
        ([1, 1], [[2, 3], [4, 6]], [5, 12], "Scaled inconsistent constraints"),
        ([1, 1, 1], [[1, 2, 3], [1, 2, 3]], [1, 0], "3-variable inconsistent constraints"),
        ([1, 1], [[-1, -1]], [5], "Negative LHS with positive RHS for x >= 0"),
    ]

    for c, A, b, desc in infeasible_cases:
        res = solve_exact_primal_dual_lp(c, A, b)
        assert not res.is_ok, f"Infeasible case '{desc}' should have been refused"
        assert res.code == RefusalCode.SCOPE_VIOLATION, (
            f"Case '{desc}': expected SCOPE_VIOLATION, got {res.code}"
        )
        assert "infeasible" in res.message.lower()


# =====================================================================
# 7. Simplex LP: Strictly Unbounded LPs (Must Return UNBOUNDED)
# =====================================================================

def test_adversarial_simplex_strictly_unbounded():
    """Verify that strictly unbounded LPs are refused with UNBOUNDED, never SCOPE_VIOLATION."""
    unbounded_cases = [
        ([-1, 0], [[1, -1]], [1], "min -x1 s.t. x1 - x2 = 1"),
        ([-1, -1, 0, 0], [[1, 0, -1, 0], [0, 1, 0, -1]], [2, 3], "2 unconstrained rays"),
        ([-2, 1, 0], [[1, -3, -1]], [5], "min -2x1 + x2 s.t. x1 - 3x2 - x3 = 5"),
        ([-5, -3, 0, 0], [[1, 0, -1, 0], [0, 1, 0, -1]], [1, 1], "Unbounded multi-variable rays"),
    ]

    for c, A, b, desc in unbounded_cases:
        res = solve_exact_primal_dual_lp(c, A, b)
        assert not res.is_ok, f"Unbounded case '{desc}' should have been refused"
        assert res.code == RefusalCode.UNBOUNDED, (
            f"Case '{desc}': expected UNBOUNDED, got {res.code}"
        )
        assert "unbounded" in res.message.lower()


# =====================================================================
# 8. Simplex LP: Over-Constrained Systems (m > n)
# =====================================================================

def test_adversarial_simplex_overconstrained_m_greater_than_n():
    """Verify that over-constrained systems (m > n) resolve to exact dual certificates."""
    overconstrained_cases = [
        ([1], [[1], [2]], [1, 2], "m=2, n=1 consistent system"),
        ([5], [[1], [3], [5]], [2, 6, 10], "m=3, n=1 consistent system"),
        ([3, 4], [[1, 1], [2, 1], [3, 2]], [3, 4, 7], "m=3, n=2 consistent system"),
        ([2, 5], [[1, 0], [0, 1], [1, 1], [2, -1]], [2, 3, 5, 1], "m=4, n=2 consistent system"),
        (
            [1, 2, 3],
            [
                [1, 0, 0],
                [0, 1, 0],
                [0, 0, 1],
                [1, 1, 0],
                [1, 1, 1],
            ],
            [1, 1, 1, 2, 3],
            "m=5, n=3 consistent system",
        ),
    ]

    for c, A, b, desc in overconstrained_cases:
        res = solve_exact_primal_dual_lp(c, A, b)
        assert res.is_ok, f"Over-constrained case '{desc}' failed: {res}"
        cert = res.value
        assert cert.duality_gap_zero is True, f"Non-zero duality gap in '{desc}'"
        assert cert.complementary_slackness is True, f"Complementary slackness failed in '{desc}'"
        v = verify_dual_witness_certificate(cert, c, A, b)
        assert v.is_ok and v.value is True, f"Certificate verification failed in '{desc}': {v}"


# =====================================================================
# 9. Simplex LP: Beale's Degenerate Cycling Tableau (Bland's Rule)
# =====================================================================

def test_adversarial_simplex_beale_cycling_blands_rule():
    """Verify that Bland's rule terminates on Beale's degenerate cycling LP."""
    c_beale = [Fraction(-3, 4), Fraction(20, 1), Fraction(-1, 2), Fraction(6, 1), 0, 0, 0]
    A_beale = [
        [Fraction(1, 4), Fraction(-8, 1), Fraction(-1, 1), Fraction(9, 1), 1, 0, 0],
        [Fraction(1, 2), Fraction(-12, 1), Fraction(-1, 2), Fraction(3, 1), 0, 1, 0],
        [0, 0, 1, 0, 0, 0, 1],
    ]
    b_beale = [0, 0, 1]

    # Without Bland's rule, this cycles indefinitely. With Bland's rule, it terminates in 6 pivots.
    res_beale = solve_exact_primal_dual_lp(c_beale, A_beale, b_beale, max_pivots=50)
    assert res_beale.is_ok, f"Beale's LP failed: {res_beale}"
    cert_beale = res_beale.value
    assert cert_beale.primal_cost == Fraction(-5, 4), (
        f"Beale's optimal cost expected -5/4, got {cert_beale.primal_cost}"
    )
    assert cert_beale.dual_cost == Fraction(-5, 4)
    assert cert_beale.duality_gap_zero is True
    assert cert_beale.complementary_slackness is True

    v_beale = verify_dual_witness_certificate(cert_beale, c_beale, A_beale, b_beale)
    assert v_beale.is_ok and v_beale.value is True


# =====================================================================
# 10. Simplex LP: Pivot Budget Exhaustion
# =====================================================================

def test_adversarial_simplex_pivot_budget_exhaustion():
    """Verify that budget exhaustion returns Refused(BUDGET_EXHAUSTED)."""
    c_beale = [Fraction(-3, 4), Fraction(20, 1), Fraction(-1, 2), Fraction(6, 1), 0, 0, 0]
    A_beale = [
        [Fraction(1, 4), Fraction(-8, 1), Fraction(-1, 1), Fraction(9, 1), 1, 0, 0],
        [Fraction(1, 2), Fraction(-12, 1), Fraction(-1, 2), Fraction(3, 1), 0, 1, 0],
        [0, 0, 1, 0, 0, 0, 1],
    ]
    b_beale = [0, 0, 1]

    res = solve_exact_primal_dual_lp(c_beale, A_beale, b_beale, max_pivots=2)
    assert not res.is_ok
    assert res.code == RefusalCode.BUDGET_EXHAUSTED
    assert "Simplex pivot budget exhausted" in res.message


# =====================================================================
# 11. Simplex LP: Redundant Constraints and Special Structures
# =====================================================================

def test_adversarial_simplex_redundant_constraints_and_special_structures():
    """Verify handling of redundant constraints, zero RHS (b=0), and zero cost (c=0)."""
    # 1. Redundant rows: Row 2 is 2 * Row 1
    c1 = [1, 2]
    A1 = [[1, 2], [2, 4]]
    b1 = [3, 6]
    res1 = solve_exact_primal_dual_lp(c1, A1, b1)
    assert res1.is_ok
    assert res1.value.duality_gap_zero is True
    assert verify_dual_witness_certificate(res1.value, c1, A1, b1).is_ok

    # 2. Multiple redundant rows with negative b normalization
    c2 = [2, 3]
    A2 = [[1, 1], [2, 2], [3, 3], [-1, -1]]
    b2 = [1, 2, 3, -1]
    res2 = solve_exact_primal_dual_lp(c2, A2, b2)
    assert res2.is_ok
    assert res2.value.duality_gap_zero is True
    assert verify_dual_witness_certificate(res2.value, c2, A2, b2).is_ok

    # 3. Bounded homogeneous LP (b=0): min x1 + x2 s.t. x1 - x2 = 0 -> optimal x = (0, 0)
    res_b0 = solve_exact_primal_dual_lp([1, 1], [[1, -1]], [0])
    assert res_b0.is_ok
    assert res_b0.value.primal_cost == Fraction(0, 1)
    assert res_b0.value.duality_gap_zero is True
    assert verify_dual_witness_certificate(res_b0.value, [1, 1], [[1, -1]], [0]).is_ok

    # 4. Zero cost vector (c=0): optimal cost is 0
    res_c0 = solve_exact_primal_dual_lp([0, 0], [[1, 1]], [2])
    assert res_c0.is_ok
    assert res_c0.value.primal_cost == Fraction(0, 1)
    assert res_c0.value.duality_gap_zero is True
    assert verify_dual_witness_certificate(res_c0.value, [0, 0], [[1, 1]], [2]).is_ok

    # 5. Negative coefficients and negative RHS
    res_neg = solve_exact_primal_dual_lp([2, 5], [[-1, -2]], [-3])
    assert res_neg.is_ok
    assert res_neg.value.duality_gap_zero is True
    assert verify_dual_witness_certificate(res_neg.value, [2, 5], [[-1, -2]], [-3]).is_ok


# =====================================================================
# 12. Simplex LP: Randomized Solvable LPs Suite (50 Trials)
# =====================================================================

def test_adversarial_simplex_random_solvable_lps_zero_duality_gap():
    """Verify exact zero duality gap and complementary slackness across 50 randomized LPs."""
    rng = random.Random(1337)
    for trial in range(50):
        m = rng.randint(1, 5)
        n = rng.randint(1, 6)

        # Construct feasible x_true >= 0
        x_true = [Fraction(rng.randint(0, 5), rng.randint(1, 3)) for _ in range(n)]
        if all(v == 0 for v in x_true):
            x_true[0] = Fraction(1, 1)

        # Random matrix A
        A_rand = [
            [Fraction(rng.randint(-3, 5), rng.randint(1, 2)) for _ in range(n)]
            for _ in range(m)
        ]

        # Consistent b = A x_true
        b_rand = [sum(A_rand[i][j] * x_true[j] for j in range(n)) for i in range(m)]

        # Construct dual-feasible cost c = A^T y_true + s_true with s_true >= 0
        y_true = [Fraction(rng.randint(-2, 2), 1) for _ in range(m)]
        s_true = [Fraction(rng.randint(0, 3), 1) for _ in range(n)]
        c_rand = [sum(A_rand[i][j] * y_true[i] for i in range(m)) + s_true[j] for j in range(n)]

        res = solve_exact_primal_dual_lp(c_rand, A_rand, b_rand, max_pivots=1000)
        assert res.is_ok, f"Trial {trial} (m={m}, n={n}) failed: {res}"
        cert = res.value
        assert cert.duality_gap_zero is True
        assert cert.complementary_slackness is True
        assert cert.primal_cost == cert.dual_cost
        v = verify_dual_witness_certificate(cert, c_rand, A_rand, b_rand)
        assert v.is_ok and v.value is True, f"Trial {trial} certificate invalid: {v}"


# =====================================================================
# 13. Simplex LP: Fail-Closed Type and Dimension Firewalls
# =====================================================================

def test_adversarial_simplex_fail_closed_firewalls():
    """Verify that floats, booleans, ragged matrices, and mismatched dimensions are rejected."""
    # Float in c
    assert not solve_exact_primal_dual_lp([0.5, 1], [[1, 1]], [1]).is_ok
    # Float in A
    assert not solve_exact_primal_dual_lp([1, 1], [[0.5, 1]], [1]).is_ok
    # Float in b
    assert not solve_exact_primal_dual_lp([1, 1], [[1, 1]], [0.5]).is_ok
    # Boolean in c
    assert not solve_exact_primal_dual_lp([True, 1], [[1, 1]], [1]).is_ok
    # Boolean in b
    assert not solve_exact_primal_dual_lp([1, 1], [[1, 1]], [False]).is_ok
    # Dimension mismatch
    assert not solve_exact_primal_dual_lp([1, 1], [[1, 1, 1]], [1]).is_ok
    assert not solve_exact_primal_dual_lp([1, 1], [[1, 1]], [1, 2]).is_ok
    # Empty inputs
    assert not solve_exact_primal_dual_lp([], [], []).is_ok
    assert not solve_exact_primal_dual_lp([1], [], []).is_ok
    # Non-matrix A
    assert not solve_exact_primal_dual_lp([1], [1], [1]).is_ok
