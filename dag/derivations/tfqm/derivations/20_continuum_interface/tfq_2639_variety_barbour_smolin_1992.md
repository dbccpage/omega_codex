# [TFQ-2639] Barbour and Smolin 1992: extremal variety as the action

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `SOURCE_RECORD` (this page); claim nodes `VAR-*` carry their own statuses
> **DAG nodes**: `VAR-BARBOUR-SMOLIN-1992-SOURCE` and the nodes listed in section 3
> **Parent record**: `TFQ-0085` (reading order only)

**AuthorityEffect:** None. This page records an external paper, states what in it is finite, checks one finite model exactly, and names each step that leaves the finite. Nothing in the paper is used as a premise of any result of this repository.

Status: AI-drafted, awaiting human review.

Source: J. Barbour and L. Smolin, "Extremal variety as the foundation of a cosmological quantum theory", arXiv:hep-th/9203041 v1 (17 March 1992). Section and equation numbers below are the paper's.

Tags: **Witnessed** = an independent record exists (exact computation, quote). **Derived** = an argument written here, not machine-checked. **Supplied** = taken from the source or the literature, not checked here.

## 1. The claim

A system is N elements with no coordinates and no individual properties. Each element has a view of the others, and the variety of the system is the sum over pairs of how different two views are, V = Σ_{i≠j} D_ij (eq. 1). A dynamical system is defined "by setting the action of the system equal to its variety": the state is one at which V is, at least locally, maximal at fixed N (abstract; Sec. 3). **Supplied.**

## 2. What is finite and what it costs to leave it

| Part | Finite? | What the source does | Tag |
|---|---|---|---|
| Graph model (Sec. 4): connected graphs on N points, V' = Σ_i 1/R_i (eq. 5) | yes: 2^{N(N−1)/2} graphs, integer K_ij, fraction V' | Monte Carlo on graphs up to about a thousand points | Supplied; finite check of Leibniz ⇔ asymmetric for N ≤ 6 **Witnessed** (TFQ-2640) |
| Ring of P sites, N particles (Sec. 5.1, eq. 6) | yes | numerical local extrema | Supplied |
| Ring of P black or white sites (Sec. 5.2, V'' = 1/Σ K_ij, eq. 7) | yes | exhaustive for P ≤ 25: none Leibnizian for P < 7, one for P = 7 | Supplied (not rerun) |
| Views as 0/1 vectors with the Euclidean norm (eq. 4) | yes: D_ij is the square root of an integer | stated | Supplied |
| Action = variety, maximal at fixed N | yes: a finite set always has a maximum | posited | Supplied (TFQ-2641) |
| B1: plane model (Sec. 5.3), real positions, real angles, U(1)^N (eq. 10) | no | 50-point simulation; figures "are not actually extremals" | admission, Supplied |
| B2: S = ∫dt (T + V) (eq. 11), S = ∫dt √T′ √V (eq. 12) | no: time continuum, R^n, kinetic energy | proposed; "we are presently studying such systems" | admission, OPEN (TFQ-2642) |
| B3: geometry "emerges in the thermodynamic limit" | no: N → ∞ | conjecture; no limit taken | admission, OPEN |
| B4: non-local hidden-variable models of quantum mechanics (Sec. 6.2) | no | conjecture | admission, OPEN |

The finite part of the paper is exact as written and needs no continuum. Every step to geometry, dynamics in time or quantum mechanics is a conjecture in the source and carries a price this repository would have to pay explicitly: a declared finite family indexed by N and an error budget, or the QM-001-C11 fence stops it.

## 3. Claim nodes

| Node | Paper | Verdict | Tag |
|---|---|---|---|
| `VAR-BARBOUR-SMOLIN-1992-SOURCE` | whole paper | source record | Supplied |
| `VAR-GRAPH-LEIBNIZ-IFF-ASYMMETRIC` | Sec. 4 | a connected graph is Leibnizian iff its automorphism group is trivial; none for 2 ≤ N ≤ 5, eight for N = 6; for N = 6, V' takes the value 4 once, 5 six times and 6 once, so the maximum V' = 6 (the bound N) selects exactly one graph up to isomorphism | Witnessed (exact enumeration); proof Derived |
| `VAR-ACTION-EQUALS-VARIETY` | abstract, Sec. 3 | posited; several inequivalent varieties and no rule selecting one | Supplied |
| `VAR-BS-CONTINUUM-AND-QUANTUM-CONJECTURES` | Secs. 5.3, 6.2, 7 | B1–B4 are conjectures in the source | OPEN |

## 4. How this sits next to this repository

In this repository the action is also supplied. The finite path sums (TFQ-0239, TFQ-0242, TFQ-0243) take a declared discrete Lagrangian as input. The finite cost Φ₁([x]) = inf_α ‖x − d₀α‖_{1,w} is the minimum of a convex function, so it has no saddle points and is not a δS = 0 principle; Γ₂ = ‖d₁h‖₁ = 0 is a closure condition. Barbour and Smolin replace "stationary action" by "maximal variety on a finite set", which, like Φ₁, is an extremum that exists by finiteness and needs no derivative. **Derived.** Whether Φ₁ and a variety are the same kind of quantity (both are functions of how records differ) is not settled: Φ₁ measures the cheapest correction of a record by a coboundary, and V measures how far apart the views of elements are. No map between them is stated here.

## 5. Evidence

- `dag/derivations/20_continuum_interface/checks/var-graph-leibniz-iff-asymmetric.py`: exhaustive, integers and fractions only, imports no repository code.
