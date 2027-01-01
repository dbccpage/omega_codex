## RW-039 — Common representation and representation-changing transitions

### 1. Inherited state

I take as inherited the evaluator-assigned records for RW-031 through RW-038: finite scalar comparison complexes; reversible and irreversible token witnesses; face-boundary word residuals; local bijective presentation changes; nonnegative duration records with route minima; non-conjugate finite actions sharing word-identity data; and the RW-038 contextual table whose CHSH quantity is 82/29 and whose signed Fourier weight is negative. I also preserve the older caveats: RW-001 through RW-030 were not host-verified; RW-018 through RW-030 retain unresolved data such as c1..c8 and E; and none of the accumulated material derives physical geometry, curvature, quantum mechanics, or gauge theory.

These inherited records are inputs to this walk, not claims re-certified here.

### 2. Newly admitted demand

The walk demand is D_COMB: construct one representation that simultaneously carries the accumulated component demands, preserves concatenation on each shared record, and exposes comparison maps between presentations. A secondary sub-demand is D_TRANS: determine whether representation-changing transitions can be witnessed and which composition laws they satisfy. D_TRANS is not silently strengthened into “transitions form a category, groupoid, or higher category.”

### 3. Existing representation

Before this walk the accumulated data are held in a family of component representations rather than in one synchronized carrier: scalar rational/integer records, finite state or token maps, face-word products, duration graphs, and contextual signed weights or real matrices. Each has its own local composition or evaluation law. There was no general transition schema between these presentations.

### 4. Branch A: conservative synchronization

Use only the already admitted finite schemas. For a finite family of component representations q_i:S→Q_i, form the tagged product

q(s) = (q_i(s))_{i∈I} ∈ ∏_{i∈I} Q_i.

Where components concern different record types, attach a finite tag or use a disjoint tagged union. Componentwise concatenation is defined coordinate by coordinate when an edge sequence is concatenated. Every component comparison is recovered by the projection π_i. Duration route minima, which are closure operations rather than group multiplication, remain functions of the duration coordinate alone. Context weights remain a rational coordinate.

This construction adds no probabilistic, geometric, categorical, or physical primitive. It refines equality: records once equal in scalar Q may now differ in a state coordinate, as already required by RW-031, RW-032, and RW-037. It does not delete any previously supported demand. Consequently Branch A succeeds for D_COMB, conditional on the recorded demand descriptions being componentwise and on no undeclared cross-component constraint being present.

### 5. Branch B: local-chart and transition-first presentation

A genuinely different presentation keeps a finite cover of charts, one chart for each local demand, and records partial overlap compatibility maps rather than one global tuple. For the recorded finite data the charts can be glued by record labels, so it also succeeds. It requires additional assumptions: chosen cover, overlap witnesses, and a rule for assembling cross-chart comparisons. Its maps to Branch A are the chart projections and the assembled tuple.

On the recorded finite family this Branch B is equivalent, under those comparison maps, to the tagged product. It loses immediate global tuple access and may admit non-unique or non-invertible overlap maps. Thus it is not preferred because no admitted demand separates it from Branch A. This invokes AB-NOVELTY: packaging a cover is not a new representational capacity when its comparison maps recover the tagged product.

### 6. Minimal separating witness and the precise obstruction

The obstruction is to a scalar-only or uniformly scalarized representation, not to a tagged product.

Take three token states {0,1,2}, p=(0 1), q=(1 2), and two histories s=[p,q], t=[q,p], each edge carrying scalar weight 1. Under scalar-only Q, both histories have sum 2 and the same unordered multiset {1,1}. Order-aware token transport differs: starting at 0, p then q sends it to 2, while q then p sends it to 1. Thus the scalar presentation cannot satisfy the already admitted order demand.

This is a two-history separator. If one requires reversible state maps, three states are minimal: every permutation of a two-state set commutes, so no two-state reversible witness can separate p q from q p. If non-reversible maps are allowed, RW-032 already supplies a two-state witness; invertibility is not necessary in general.

There is no corresponding obstruction to the componentwise tagged product. The only way to manufacture one is to impose an extra cross-demand identity or force all components to use one scalar operation before testing that requirement.

### 7. Adversarial review and transition laws

A representation-changing witness between finite action presentations R=(X,g_a) and R'=(Y,g'_a) is a total map h:X→Y satisfying h∘g_a = g'_a∘h for the declared action alphabet. For a fixed declared demand set D, identity maps preserve D; two composable D-preserving maps compose to a D-preserving map; and composition is associative because it is composition of functions. Naming this a category would add no mathematics, so I do not assume the name.

It is not a groupoid. The constant map from a two-point swap action to the one-point trivial action preserves the action equations but has no inverse because the carriers have different sizes. Four distinct maps preserve two trivial actions on a two-point carrier, so witnesses need not be unique.

If maps carry different declared demand certificates, composition preserves only demands certified along every arrow, hence at most their intersection. It does not preserve the union by default. If arbitrary partial maps are admitted without support restrictions, two nonempty partial maps can compose to empty support; therefore nonempty partial witnesses do not have unrestricted closure. Restricting to total witnesses on matching carriers removes both ambiguities.

No additional higher composition law has been derived, and none is assumed.

### 8. Exact mathematical claims and hypotheses

The formal product theorem is conditional on the inherited finite record schemas and on there being no undeclared cross-component constraint; it is not a claim of minimality or necessity. Finite claims are isolated in the checker below, including exact arithmetic, route minima, action calculations, transition inverse failure, partial-composition failure, and negative controls. The CHSH signed-weight calculation is retained as arithmetic; it is not promoted to a quantum claim.

### 9. Lean

No Lean file is supplied or executed in this run. No Lean claim is marked CHECKED.

### 10. Executable checker

The checker below is finite and self-contained. It tests the scalar separator, a concrete tagged product, the duration route minimum, the CHSH signed-weight arithmetic, non-invertible transitions, partial-map closure failure, and a negative control requiring rejection of the signed weights as a nonnegative global ±1 distribution.

### 11. Verification receipts

No host receipt is available at drafting time. The host executes the checker and issues the only valid receipt. All finite statuses below are therefore submitted for host checking; the mathematical product theorem is proved conditionally, not certified by finite enumeration.

### 12. Newly discovered operads

- **OP-SYNC**: construct a synchronized component product with projections and coordinatewise laws. Evidence: the product theorem and concrete checker; open obligation: cross-component demands and minimality.
- **OP-TRANSITION-COMPOSE**: compose total action-preserving maps, track declared-demand intersections, and distinguish partial supports. Evidence: closure/associativity proof and finite non-invertibility/partial-map checks; open obligation: higher structure and criteria for uniqueness or reversibility.

### 13. Newly discovered antibodies

- **AB-UNIFORM-CARRIER**: rejects forcing all demands into scalar Q or one permutation action without a separating witness and without testing the cost of extra coordinates.
- **AB-FORCED-GROUPOID**: rejects claims that every representation-changing transition is invertible or unique when non-injective witnesses and multiple maps exist.

Existing antibodies AB-NOVELTY, AB-IMPORT, AB-DEMAND-DRIFT, AB-NECESSITY, and AB-UNDERDETERMINATION are also active in the review above.

### 14. Remaining residuals

The minimal common representation is not established. Any future demand coupling two formerly independent coordinates could create a real obstruction or consistency condition; none is witnessed in the carried ledger. The identities and algebraic properties of transition witnesses beyond total function composition remain open. Partial-map and lossy-quotient presentations remain unresolved under future demands. The inherited c1..c8/E and RW-035 quotient residuals are untouched. Priority or uniqueness of the tagged product is not claimed.

### 15. Next frontier

RW-040 should introduce a finite demand that genuinely couples at least two previously independent coordinates—for example a relation between ordered token transport and a scalar or duration cycle condition—then test whether the tagged product satisfies it or whether a separating pair forces a constrained fiber product rather than the full product. In parallel, it should test whether non-invertible transition witnesses can be compared only through common quotients and whether any composition law beyond total maps is actually forced.

```python
# CHECKER
import sys
import itertools
from fractions import Fraction

failures = []

def report(cid, ok):
    if ok:
        print("CHECK " + cid + ": PASS")
    else:
        print("CHECK " + cid + ": FAIL")
        failures.append(cid)

def compose_perm(p, q):
    # apply p first, then q
    return tuple(q[p[i]] for i in range(len(p)))

def perm_product(gens, n):
    r = tuple(range(n))
    for g in gens:
        r = compose_perm(r, g)
    return r

# RW-039.C-3: scalar-only separator
p = (1, 0, 2)
q = (0, 2, 1)
seq_ab = [p, q]
seq_ba = [q, p]
scalar_ab = sum([1, 1])
scalar_ba = sum([1, 1])
multiset_equal = sorted([1, 1]) == sorted([1, 1])
perm_ab = perm_product(seq_ab, 3)
perm_ba = perm_product(seq_ba, 3)
token_0_ab = perm_ab[0]
token_0_ba = perm_ba[0]
report(
    "RW-039.C-3",
    scalar_ab == 2 and scalar_ba == 2 and multiset_equal
    and perm_ab != perm_ba and token_0_ab != token_0_ba
)

# RW-039.C-4: concrete tagged product carries scalar, duration and permutation
edge_a = (Fraction(1), Fraction(2), p)
edge_b = (Fraction(1), Fraction(3), q)

def project_path(path, nstates):
    scalar_total = sum((e[0] for e in path), Fraction(0))
    duration_total = sum((e[1] for e in path), Fraction(0))
    perm = tuple(range(nstates))
    for e in path:
        perm = compose_perm(perm, e[2])
    return (scalar_total, duration_total, perm)

prod_s = project_path([edge_a, edge_b], 3)
prod_t = project_path([edge_b, edge_a], 3)
edge_c = (Fraction(-1), Fraction(1), (0, 1, 2))
joined = [edge_a, edge_b] + [edge_c]
joined_proj = project_path(joined, 3)
expected_scalar = prod_s[0] + edge_c[0]
expected_duration = prod_s[1] + edge_c[1]
expected_perm = compose_perm(prod_s[2], edge_c[2])
report(
    "RW-039.C-4",
    prod_s[0] == prod_t[0] == Fraction(2)
    and prod_s[2] != prod_t[2]
    and joined_proj == (expected_scalar, expected_duration, expected_perm)
    and prod_s[1] == Fraction(5)
)

# RW-039.C-5: duration route minimum
INF = Fraction(10 ** 6)
dist = [
    [Fraction(0), Fraction(2), Fraction(10)],
    [INF, Fraction(0), Fraction(3)],
    [INF, INF, Fraction(0)],
]
for k in range(3):
    for i in range(3):
        for j in range(3):
            cand = dist[i][k] + dist[k][j]
            if cand < dist[i][j]:
                dist[i][j] = cand
report(
    "RW-039.C-5",
    dist[0][2] == Fraction(5)
    and Fraction(2) + Fraction(3) == Fraction(5)
    and Fraction(5) < Fraction(10)
)

# RW-039.C-6 and NEG-1: contextual arithmetic and signed Fourier weights
c00 = Fraction(20, 29)
c01 = Fraction(20, 29)
c10 = Fraction(21, 29)
c11 = Fraction(-21, 29)
chsh = c00 + c01 + c10 - c11

weighted = []
for a0, a1, b0, b1 in itertools.product((1, -1), repeat=4):
    w = Fraction(1, 16) * (
        Fraction(1)
        + c00 * a0 * b0
        + c01 * a0 * b1
        + c10 * a1 * b0
        + c11 * a1 * b1
    )
    weighted.append((w, a0, a1, b0, b1))

sum_w = sum((item[0] for item in weighted), Fraction(0))
mom00 = sum((item[0] * item[1] * item[3] for item in weighted), Fraction(0))
mom01 = sum((item[0] * item[1] * item[4] for item in weighted), Fraction(0))
mom10 = sum((item[0] * item[2] * item[3] for item in weighted), Fraction(0))
mom11 = sum((item[0] * item[2] * item[4] for item in weighted), Fraction(0))
minimum_weight = min(item[0] for item in weighted)
assignment_bound_ok = all(
    (a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1) <= 2
    for a0, a1, b0, b1 in itertools.product((1, -1), repeat=4)
)

report(
    "RW-039.C-6",
    chsh == Fraction(82, 29)
    and chsh > Fraction(2)
    and sum_w == Fraction(1)
    and mom00 == c00
    and mom01 == c01
    and mom10 == c10
    and mom11 == c11
    and minimum_weight < 0
    and assignment_bound_ok
)

def is_nonnegative_global_distribution(entries):
    return all(item[0] >= 0 for item in entries)

# Negative control: this predicate must reject the signed weights.
report(
    "RW-039.NEG-1",
    not is_nonnegative_global_distribution(weighted)
    and Fraction(82, 29) > Fraction(2)
)

# Total action-preserving maps and non-invertibility
swap = (1, 0)
trivial_one = (0,)
trivial_two = (0, 1)

def preserves_action(h, source_action, target_action):
    for x in range(len(source_action)):
        if h[source_action[x]] != target_action[h[x]]:
            return False
    return True

h_const = (0, 0)  # two states to one state
preserves_const = preserves_action(h_const, swap, trivial_one)

inverse_exists = False
for image in (0, 1):
    g = (image,)  # one state to two states
    left_inverse_ok = all(g[h_const[x]] == x for x in range(2))
    right_inverse_ok = (h_const[g[0]] == 0)
    if left_inverse_ok and right_inverse_ok:
        inverse_exists = True

identity_two = (0, 1)
trivial_map_count = 0
for f0, f1 in itertools.product((0, 1), repeat=2):
    f = (f0, f1)
    if preserves_action(f, identity_two, identity_two):
        trivial_map_count += 1

report(
    "RW-039.C-8",
    preserves_const and (not inverse_exists) and trivial_map_count == 4
)

# Same witness rejects universal invertibility / groupoid claim
report(
    "RW-039.C-11",
    preserves_const and not inverse_exists
)

# RW-039.C-10: unrestricted nonempty partial maps can compose to empty support
partial_p = {0: 1, 1: 1}
partial_q = {0: 0}
partial_comp = {}
for x in partial_p:
    y = partial_p[x]
    if y in partial_q:
        partial_comp[x] = partial_q[y]
report(
    "RW-039.C-10",
    len(partial_p) > 0
    and len(partial_q) > 0
    and len(partial_comp) == 0
)

if failures:
    sys.exit(1)
```

```json
{
  "walk": "RW-039",
  "demand": "Determine whether a single representation can satisfy the accumulated admitted demands while preserving composition and comparison laws, identify any precise obstruction, and test whether representation-changing transitions admit a witnessed composition calculus without assuming a category, groupoid, or higher category.",
  "existing_representation": "The recorded inherited family of separate finite presentations: rational/integer graph comparison records, finite token/state maps, face-boundary word residuals, nonnegative duration records with route minima, and the RW-038 contextual table with signed weights or real matrices. No synchronized tuple or general transition schema was yet admitted.",
  "branch_A": {
    "summary": "Form the tagged componentwise product of all accumulated representations, with disjoint tags for separate record domains, projections to each component, and coordinatewise path composition plus componentwise evaluation of route minima and contextual weights.",
    "succeeds": "yes",
    "why": "Every recorded demand that factors through a component remains recoverable by projection; concatenation is preserved coordinatewise; refinement separates scalar-equal ordered histories as already required. It uses only inherited finite records, rationals, finite maps and signed weights, introducing no new physical or categorical container."
  },
  "branch_B": {
    "lost_distinction": "A scalar-only presentation loses the ordered distinction between action products p q and q p on three tokens while retaining equal scalar sums and equal unordered scalar multisets.",
    "separating_witness": {
      "s": "Three-token sequence p then q, with p=(0 1), q=(1 2), and scalar edge weights 1,1.",
      "t": "Three-token sequence q then p, with the same two scalar weights 1,1.",
      "q_equal": "Both have scalar sum 2 and the same scalar multiset {1,1}.",
      "demand_differs": "Applying p then q sends token 0 to 2; applying q then p sends token 0 to 1, so the ordered state-transport demand differs."
    },
    "structure": "A local-chart presentation with one chart per demand and partial overlap compatibility maps, treated as recorded finite data rather than as a preassumed category.",
    "comparison_maps": "Chart projections to the component data and record-label identity on overlaps assemble the local charts into the Branch-A tuple on the recorded finite data.",
    "preserved_demands": [
      "RW-001/RW-002 scalar cycle defects and potential obstruction",
      "RW-031 through RW-034 ordered token transport and face-boundary residuals",
      "RW-035 local bijective presentation preservation",
      "RW-036 nonnegative duration path sums and route minima",
      "RW-038 four-context arithmetic and signed Fourier weight"
    ],
    "newly_satisfied_demands": [
      "D_COMB by localized charts and overlap glue",
      "D_TRANS by explicit overlap maps"
    ],
    "assumptions": [
      "A finite chosen cover of records exists.",
      "Overlap compatibility can be witnessed and does not create a new contradiction.",
      "Assembly of local charts is permitted where needed."
    ],
    "information_lost": "Immediate global tuple access; overlap maps may be non-unique or non-invertible, and partial support restrictions must be declared separately.",
    "succeeds": "yes"
  },
  "preferred_branch": "A",
  "preferred_reason": "Both branches satisfy the recorded finite demand family, but Branch A needs no cover, gluing, or partial-overlap assumptions. On the recorded data Branch B is equivalent to Branch A under chart projections and overlap maps, so it does not provide a separating representational gain and is not preferred under the conservative-branch rule.",
  "seats_invoked": [
    {
      "seat": "Begemot",
      "finding": "Generated the tagged-product branch and the local-chart branch without privileging either."
    },
    {
      "seat": "Koroviev",
      "finding": "Attacked product triviality and the unstated assumption that accumulated demands are componentwise; recorded cross-component constraints as an open condition."
    },
    {
      "seat": "Polina",
      "finding": "Separated three meanings of 'single representation': one scalar codomain, one synchronized tuple, and one carrier. Only the scalar-only demand has a witnessed obstruction."
    },
    {
      "seat": "Annushka",
      "finding": "Constructed the three-token commutator separator, the non-invertible two-to-one transition, the four-map non-uniqueness case, and the empty-support partial-composition case."
    },
    {
      "seat": "Margarita",
      "finding": "Compared branches against the same D_COMB and did not treat product packaging as structural novelty."
    },
    {
      "seat": "The Master",
      "finding": "Stated the product theorem and transition composition laws with explicit matching-carrier and declared-demand hypotheses."
    },
    {
      "seat": "Jeremy",
      "finding": "Required finite executable checks for all arithmetic, permutation, shortest-path, transition, and negative-control assertions."
    },
    {
      "seat": "Abadonna",
      "finding": "Blocked promotion of bounded finite checks into universal minimality or necessity claims."
    },
    {
      "seat": "Pilate",
      "finding": "Preserved the distinction between host evaluation and self-narration; no local narrative was treated as verification."
    },
    {
      "seat": "Aphranius",
      "finding": "Host execution receipt is unavailable at drafting; only the host checker run can certify finite checks."
    },
    {
      "seat": "Woland",
      "finding": "Selected Branch A provisionally for conservative synchronization while retaining the unresolved cross-demand and transition-calculus frontier."
    }
  ],
  "claims": [
    {
      "id": "RW-039.C-1",
      "status": "PROVED",
      "text": "If a finite family of representations q_i and their comparison laws are componentwise, then the tagged product q=(q_i) recovers every q_i by projection, refines equality without deleting component information, and preserves concatenation and component evaluation laws coordinatewise.",
      "checker_covers": false
    },
    {
      "id": "RW-039.C-2",
      "status": "PROVED",
      "text": "Under RW-039.C-14, the recorded accumulated demand family admits the Branch-A synchronized representation; no obstruction to simultaneous representation is witnessed. This is conditional and does not assert minimality or uniqueness.",
      "checker_covers": false
    },
    {
      "id": "RW-039.C-3",
      "status": "CHECKED",
      "text": "The two histories p q and q p on three tokens have equal scalar sum 2 and equal unordered scalar multisets, but send token 0 to 2 and 1 respectively, so scalar-only Q cannot satisfy the ordered transport demand.",
      "checker_covers": true
    },
    {
      "id": "RW-039.C-4",
      "status": "CHECKED",
      "text": "On the checked finite paths, the tagged product simultaneously projects to scalar sum, nonnegative duration sum, and permutation product, and concatenation agrees componentwise; the equal-scalar paths remain separated by their permutation coordinate.",
      "checker_covers": true
    },
    {
      "id": "RW-039.C-5",
      "status": "CHECKED",
      "text": "For the directed duration graph with edges 0->1 of 2, 1->2 of 3, and 0->2 of 10, the route minimum 0->2 is 5, strictly below the direct 10, while duration remains nonnegative.",
      "checker_covers": true
    },
    {
      "id": "RW-039.C-6",
      "status": "CHECKED",
      "text": "The RW-038 table gives CHSH quantity 82/29>2; its sixteen signed Fourier weights on four ±1 coordinates sum to 1, reproduce all four correlations, and include at least one negative weight.",
      "checker_covers": true
    },
    {
      "id": "RW-039.C-7",
      "status": "PROVED",
      "text": "For a fixed declared demand set and matching finite carriers, total action-preserving transition maps have identities, are closed under composition, and compose associatively because they are functions preserving the declared equations.",
      "checker_covers": false
    },
    {
      "id": "RW-039.C-8",
      "status": "CHECKED",
      "text": "A constant map from a two-state swap action to the one-point trivial action preserves action equations and has no inverse; between two trivial two-state actions exactly four distinct total maps are action-preserving, so witnesses are not unique.",
      "checker_covers": true
    },
    {
      "id": "RW-039.C-9",
      "status": "PROVED",
      "text": "If adjacent transition witnesses certify different declared demand subsets, their composite can be certified only for demands preserved along every arrow and therefore at most the intersection; union preservation is not automatic.",
      "checker_covers": false
    },
    {
      "id": "RW-039.C-10",
      "status": "CHECKED",
      "text": "Two nonempty finite partial maps can have empty composable support, so unrestricted nonempty partial witnesses do not have closure without explicit support conditions.",
      "checker_covers": true
    },
    {
      "id": "RW-039.C-11",
      "status": "REFUTED",
      "text": "Every total action-preserving transition between finite carriers is necessarily invertible and the transition system is necessarily a groupoid; the two-state swap to one-point trivial quotient refutes this.",
      "checker_covers": true
    },
    {
      "id": "RW-039.C-12",
      "status": "OPEN",
      "text": "Minimality, necessity, and uniqueness of the synchronized representation under all possible future cross-component demands remain unresolved.",
      "checker_covers": false
    },
    {
      "id": "RW-039.C-13",
      "status": "OPEN",
      "text": "Whether transition witnesses support any composition structure beyond total function composition and intersection of declared demand certificates remains unresolved; none is assumed.",
      "checker_covers": false
    },
    {
      "id": "RW-039.C-14",
      "status": "ASSUMED",
      "text": "The inherited finite record schemas, finite token/action semantics, rational duration data, real/signed contextual component, and the absence of undeclared cross-demand constraints are taken from the carried state for this walk.",
      "checker_covers": false
    },
    {
      "id": "RW-039.C-15",
      "status": "REFUTED",
      "text": "A single scalar-only Q suffices to satisfy the entire accumulated demand family; the three-token ordered-product separator refutes this.",
      "checker_covers": true
    },
    {
      "id": "RW-039.NEG-1",
      "status": "REFUTED",
      "text": "The signed Fourier weight vector for the RW-038 table is a nonnegative global ±1 distribution; it contains a negative weight and CHSH 82/29 exceeds the global-assignment bound 2.",
      "checker_covers": true
    }
  ],
  "imports_declared": [
    "Finite sets, total maps, permutations, and rational arithmetic from the inherited finite-record setting.",
    "Inherited scalar comparison and duration records from RW-001 through RW-036.",
    "Inherited finite token/action semantics from RW-031 through RW-035 and RW-037.",
    "The RW-038 four-context table, signed Fourier weights, and real-matrix realization already reported in the carried state.",
    "No category, groupoid, higher category, physical metric, curvature, gauge theory, or quantum structure is imported as a premise."
  ],
  "operads": [
    {
      "name": "OP-SYNC",
      "scope": "Finite families of component representations with componentwise laws.",
      "evidence": "RW-039.C-1, RW-039.C-2, and the concrete projection/composition checks in RW-039.C-4.",
      "open_obligations": "Cross-component constraints, minimal synchronized carrier, and necessity or uniqueness."
    },
    {
      "name": "OP-TRANSITION-COMPOSE",
      "scope": "Finite total action-preserving witnesses on matching carriers; partial witnesses with explicit support and declared-demand intersections.",
      "evidence": "RW-039.C-7, RW-039.C-8, RW-039.C-9, and RW-039.C-10.",
      "open_obligations": "Higher composition objects, reversibility criteria, and uniqueness up to declared comparison maps."
    }
  ],
  "antibodies": [
    {
      "name": "AB-UNIFORM-CARRIER",
      "scope": "Claims that all accumulated demands must be forced into one scalar Q or one permutation action.",
      "evidence": "RW-039.C-3 and RW-039.C-15 separate scalar equality from ordered token action; the tagged product avoids the forced uniformization.",
      "open_obligations": "Cross-component demands that might genuinely justify a constrained carrier."
    },
    {
      "name": "AB-FORCED-GROUPOID",
      "scope": "Claims that representation-changing transitions are necessarily invertible, unique, or groupoid-like.",
      "evidence": "RW-039.C-8 and RW-039.C-11 witness a non-invertible quotient and four distinct maps between trivial actions.",
      "open_obligations": "Classifying exactly which restricted witnesses are invertible or unique."
    }
  ],
  "residuals": [
    "No universal obstruction to a common representation was found under componentwise laws; only the scalar-only restriction has a witnessed separator.",
    "Any future demand coupling independent coordinates may force a fiber-product or consistency constraint not present in the recorded family.",
    "Minimality, necessity, and uniqueness of the synchronized representation remain OPEN.",
    "Transition composition beyond total maps and fixed declared-demand certificates remains OPEN; no higher category is derived.",
    "Unrestricted partial or lossy quotient transition presentations remain unresolved under future demands.",
    "Inherited RW-018 through RW-030 c1..c8/E and RW-035 quotient residuals remain untouched.",
    "No host receipt is yet available for this checker; Lean was not executed."
  ],
  "next_frontier": "RW-040: introduce a finite cross-coordinate demand coupling ordered token transport with a scalar or duration cycle condition, then determine whether the tagged product satisfies it or whether a separating pair forces a constrained fiber product. Also test whether representation-changing witnesses can be compared through common lossy quotients without assuming invertibility or higher composition.",
  "ledger_line": "RW-039 [A_suffices]: tagged product simultaneously carries scalar, duration, token, face and signed context components; scalar-only fails AB/BA equal-sum 2 but different token transport. Total action maps compose associatively but need not invert; partial and mixed certificates need support/intersection rules. Host receipt pending."
}
```