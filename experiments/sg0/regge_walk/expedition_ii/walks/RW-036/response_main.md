# RW-036 — Geometry from Relational Demand

## 1. Inherited verified state

The inherited state is the evaluator-assigned state through RW-035. In particular:

- RW-001–RW-030 remain predominantly in integral cellular homology and finite-abelian cokernel classification. Their unresolved ledger data \(c_1,\ldots,c_8\) and \(E\) are not used, reconstructed, or promoted here.
- RW-033 established finite state-carrying examples separating scalar Q-records from path-action records.
- RW-034 distinguished declared face-word residuals from arbitrary bouquet loops.
- RW-035 proved that under finite bijective local re-presentations, local presentations form a product group; equality of parallel path maps and identity/nonidentity of closed boundary endomaps survive re-presentation, while named entries change.

No ambient metric, vector space, connection, tensor structure, or physical spacetime is inherited.

## 2. Newly admitted demand

Admit the following finite relational duration demand \(D_{\mathrm{RDUR}}\) for the geometry investigation. A finite directed graph \(G=(V,E,\ell)\) has:

1. a finite set \(V\) of marks;
2. directed local duration records \(\ell:E\to\mathbb Q_{\ge 0}\);
3. path totals \(L(v_0,\ldots,v_k)=\sum_{i=0}^{k-1}\ell(v_i,v_{i+1})\);
4. comparisons of path totals by the rational difference and sign of \(L(p)-L(q)\);
5. closed-sequence residual \(R(p)=L(p)\) for a closed directed path, preserved as an observation rather than forced to zero;
6. invariance under mark relabeling and under subdivision \(\ell(x,y)=\ell(x,z)+\ell(z,y)\);
7. route comparison: when paths from \(u\) to \(v\) exist, expose their minimum total duration; do not require symmetry or separation of distinct marks.

The demand is deliberately weaker than any demand for a metric. It does not say that distinct marks have different durations, that \(d(u,v)=d(v,u)\), or that every unrecorded pair has a determined value.

Only nonnegative rational duration records are distinguished here. Signed rational comparisons remain available through the inherited Q-representation for cycle defects; the nonnegative condition is a domain restriction, not a new carrier.

## 3. Existing representation

The inherited conservative representation supplies finite marks, directed rational comparison records, path composition by addition, cycle sums, and (when needed by loop demands) finite state maps modulo local bijective re-presentation. Addition and total order on \(\mathbb Q\) are already present. Thus path sums, path-versus-path differences, sign comparisons, closed sums, subdivision totals, and finite minima are all definable without adding a new type.

## 4. Conservative branch A

Let \(G=(V,E,\ell)\) be finite with \(\ell(e)\in\mathbb Q_{\ge0}\). Every directed path has a Q-valued total. Composition obeys

\[
L(p\cdot q)=L(p)+L(q).
\]

For two paths \(p,q\) with the same endpoints, the comparison of comparisons is the Q-value \(L(p)-L(q)\), with sign, zero/nonzero status, and order. No second-order carrier is needed.

For \(u,v\in V\), define

\[
\delta(u,v)=\min\{L(p):p\text{ is a directed }u\text{-to-}v\text{ path}\},
\]

with \(\delta(u,v)=+\infty\) when no such path exists. Because all edge weights are nonnegative, deleting a repeated-vertex cycle never increases a path total. Hence it suffices to inspect finitely many simple paths. When \(u=v\), the empty path gives \(\delta(u,u)=0\).

This \(\delta\) is a directed extended quasi-pseudometric:

\[
\delta(u,u)=0,\qquad \delta(u,v)\in\mathbb Q_{\ge0}\cup\{+\infty\},
\]
\[
\delta(u,w)\le \delta(u,v)+\delta(v,w).
\]

The triangle inequality follows by concatenating minimizing paths; extended arithmetic handles an infinite summand. Nothing forces symmetry, and nothing forces \(\delta(u,v)>0\) for distinct \(u,v\). A zero-weight directed cycle can identify two distinct marks operationally.

Closed-sequence residuals are simply sums around directed closed paths. They are not required to vanish. A nonzero residual records inconsistency with global scalar calibration or an irreversible positive cycle; it does not create a face, a metric, or curvature.

Subdividing an edge \((x,y)\) by a new mark \(z\) with \(\ell(x,z)+\ell(z,y)=\ell(x,y)\) replaces each occurrence of that edge by a two-edge path of equal total. Old-vertex route minima and path comparisons therefore agree. Relabeling marks is equivariant. RW-035 state re-presentations do not change the Q edge records and hence do not change \(\delta\); state maps are needed only for the inherited loop-action demand, not for duration geometry.

Thus Branch A succeeds for \(D_{\mathrm{RDUR}}\). It does not determine durations for pairs that were never recorded or reached; that is underdetermination, not failure of an admitted demand.

## 5. Exploratory branch B

Three candidate structural proposals were examined.

### B1. Store \(\delta\) as a new directed quasi-pseudometric carrier

The map takes a Q-record system to its route-minimum matrix. It can be computed by finite min-plus closure, but it is a function of the existing Q data. If Q is retained, the new carrier adds no representational capacity and is rejected by AB-NOVELTY. If Q is replaced, it loses non-shortest path totals, direct-versus-path differences, closed-sequence residuals, and path multiplicity. Therefore it cannot preserve all inherited demands.

### B2. Symmetrize to a metric or symmetric pseudometric

A symmetric closure such as \(\min(\delta(u,v),\delta(v,u))\), or an independently chosen metric completion, would erase directional distinctions. A directed record \(A\to B=2\) admits both symmetric and asymmetric realizations, so imposing symmetry is an added assumption rather than a consequence. Zero-weight cycles show that distinct marks can have operational distance zero, so metric separation is also unforced.

### B3. Choose values for unrecorded pairs

With observations \(A\to B=2\) and \(A\to C=2\), the unobserved \(B,C\) comparison can be set to \(0\) or \(1\). The first gives a symmetric pseudometric with distinct points at zero distance; the second gives a metric. Both satisfy the observations and the triangle inequality. Choosing either is not licensed by the records.

Consequently no genuinely new Branch-B structure is justified. The route-minimum \(\delta\) is an admissible derived summary inside Branch A, not an escape from Q. Symmetric metric completion is external and loses directed data; arbitrary fill-in is underdetermined. There is no separating pair \(s,t\) with equal Q data and unequal admitted \(D_{\mathrm{RDUR}}\) values, because every admitted duration operation factors through Q.

## 6. Minimal separating witness

There is no valid separating witness for an escape from Q under \(D_{\mathrm{RDUR}}\). Q-equality of two systems implies equality of all edge weights, all path sums, all signs of path differences, all closed-sequence sums, and all finite route minima. For example, taking the RW-033 pair with identical zero-valued edges and identity versus swap state maps gives equal Q data and equal duration comparisons; only the earlier state-action demand separates them.

The two construction choices \(d(B,C)=0\) and \(d(B,C)=1\) above are not a Q-separating pair with different admitted duration demands. They are inequivalent optional geometric completions of the same partial observations. This is precisely the required underdetermination witness against a necessity claim for a metric.

## 7. Adversarial review

- **Begemot** generated the route-minimum, symmetric-closure, and arbitrary-fill branches.
- **Koroviev** attacked any inference from route minima to metric necessity: symmetry, positivity, and completeness are independent.
- **Polina** asked whether relative duration meant additive duration, multiplicative ratio, or clock-dependent duration. Only additive rational duration is admitted here; ratios and independent local clocks would be demand drift unless separately admitted.
- **Annushka** supplied the zero-weight cycle, the subdivision test, and the invalid \(d(B,C)=5\) triangle counterexample.
- **Margarita** preserved both \(d(B,C)=0\) and \(d(B,C)=1\) as legitimate alternatives rather than declaring one optimal.
- **Yeshua** produced the non-destructive repair: retain Q, compute \(\delta\) as a derived summary, and do not symmetrize or delete cycle information.
- **The Master** fixed the formalism to finite directed graphs with nonnegative rational weights and explicit extended arithmetic.
- **Jeremy** required every finite claim used below to appear in the executable checker.
- **Abadonna** prevented the bounded enumeration from being called a universal proof; the general proof uses cycle deletion and concatenation instead.
- **Bezdomny** preserved the unresolved \(c_1,\ldots,c_8,E\) and prior certification residuals without using them.
- **Pilate** checked for fake escape: Branch B has no separating witness, and its route-minimum variant is redundant.
- **Aphranius** noted that no independent host receipt is yet available; all local claims are only proposed for host execution.
- **Azazello** bounded the checker search to \(n=2\) and \(n=3\) finite domains plus explicit witnesses.
- **Woland** selected Branch A for this admitted demand and left metric/bilinear/connection questions open or refuted as necessity claims.

Antibodies triggered: AB-NOVELTY, AB-IMPORT, AB-DEMAND-DRIFT, AB-FAKE-ESCAPE, AB-NECESSITY, AB-UNDERDETERMINATION. AB-BASIN is not used to declare impossibility; it records that further refinement is unnecessary because the current demand is already met.

## 8. Exact mathematical claims and hypotheses

Under the finite nonnegative rational graph hypothesis:

- Path composition is associative and additive because Q-addition is associative.
- The sign comparison \(L(p)-L(q)\) is sufficient for comparisons of comparisons.
- The finite route minimum exists or is \(+\infty\), is determined by Q records, and satisfies the directed extended quasi-pseudometric inequalities.
- It need not be symmetric, need not separate distinct marks, and need not make closed-cycle sums zero.
- Subdivision preserving total edge weight preserves old-vertex route minima and comparisons.
- Identical partial duration observations admit both symmetric/asymmetric and metric/pseudometric completions.
- A nonzero closed-sequence sum refutes universal calibration, not the existence of a metric realization.
- No bilinear form, signature, connection, or tensor law is forced. Finite state maps from RW-031–RW-035 provide discrete loop-action data under local presentation changes, not a derived connection or tensorial geometry.
- Whether some future admitted demand forces those structures remains OPEN.

The unrecorded-pair fill values and the nonnegative-weight, finite-graph setting are supplied assumptions, not derived conclusions.

## 9. Lean formalization

An unexecuted Lean sketch is provided below. It is explicitly UNEXECUTED and is never classified CHECKED.

## 10. Executable finite checker

The single Python block below checks the finite route minima, bounded quasi-pseudometric instances, underdetermination examples, subdivision, cycle residual, state-presentation invariance, and negative controls. It does not claim to replace the reduction proof.

## 11. Actual verification receipts

No host execution receipt is available at authoring time. The host/evaluator alone may execute the checker and issue the receipt. All new finite statements are therefore classified PROVED from exact finite arithmetic or explicit construction, or OPEN/REFUTED/ASSUMED as appropriate; none is self-certified as host-CHECKED. In particular, the Lean block is unexecuted.

## 12. Newly discovered operads

- **OP-MINCLOSE**: construct the finite route-minimum summary from nonnegative Q records.
- **OP-PATHCOMPARE**: compare two path totals by Q-difference and sign.
- **OP-OBSCOMPLETION**: generate inequivalent metric/quasi-pseudometric completions of identical partial duration observations.

Their scope is finite directed graphs with declared nonnegative rational weights; none establishes uniqueness of an ambient geometry.

## 13. Newly discovered antibodies

- **AB-MIN-AS-METRIC**: reject promotion of a directed route minimum to a symmetric metric without separate symmetry and separation demands.
- **AB-UNRECORDED-FILL**: reject claimed determination of distances for pairs absent from the observations when inequivalent finite completions retain all observations.
- **AB-PARTIAL-METRIC**: reject calling a partial duration record a metric merely because it admits one metric completion; it may also admit a non-metric or pseudometric completion.

## 14. Remaining residuals

- Whether any future admitted demand forces symmetry, positivity of distinct-point distance, bilinear structure, signature, connection, or tensors: OPEN.
- Independent local duration units or multiplicative duration ratios: not admitted; OPEN whether they generate a separating demand.
- Infinite graphs, negative weights, and non-Archimedean comparisons: outside this walk's finite nonnegative scope.
- Prior \(c_1,\ldots,c_8,E\), raw-versus-primitive ambiguities, and RW-001–RW-030 certification residuals remain untouched.
- No physical spacetime, gauge field, curvature, quantum structure, or geometry of marks is derived.
- Host receipt remains pending.

## 15. Next research frontier

RW-037 should consider an explicitly new demand for independent local duration units or ratio comparisons between durations at different marks. It must first construct a Q-equal separating pair for that demand; otherwise the present Branch-A sufficiency remains binding. The underdetermination witnesses \(d(B,C)=0\) versus \(1\), and symmetric versus asymmetric reverse durations, should be carried forward as antibodies against premature metric promotion.

```python
# CHECKER
from fractions import Fraction as F
from itertools import product
import sys


def shortest(n, edges):
    d = [[None for _ in range(n)] for _ in range(n)]
    for i in range(n):
        d[i][i] = F(0)
    for u, v, w in edges:
        ww = F(w)
        if d[u][v] is None or ww < d[u][v]:
            d[u][v] = ww
    for k in range(n):
        for i in range(n):
            if d[i][k] is None:
                continue
            for j in range(n):
                if d[k][j] is None:
                    continue
                cand = d[i][k] + d[k][j]
                if d[i][j] is None or cand < d[i][j]:
                    d[i][j] = cand
    return d


def quasi_pseudo_ok(d):
    n = len(d)
    for i in range(n):
        if d[i][i] != F(0):
            return False
        for j in range(n):
            if d[i][j] is not None and d[i][j] < F(0):
                return False
    for i in range(n):
        for j in range(n):
            for k in range(n):
                rhs_finite = d[i][k] is not None and d[k][j] is not None
                if d[i][j] is None:
                    if rhs_finite:
                        return False
                else:
                    if rhs_finite and d[i][j] > d[i][k] + d[k][j]:
                        return False
    return True


def symmetric_ok(d):
    n = len(d)
    for i in range(n):
        for j in range(n):
            if d[i][j] != d[j][i]:
                return False
    return True


def strict_metric_ok(d):
    if not quasi_pseudo_ok(d):
        return False
    if not symmetric_ok(d):
        return False
    n = len(d)
    for i in range(n):
        for j in range(n):
            if i != j:
                if d[i][j] is None or d[i][j] <= F(0):
                    return False
    return True


results = []


def record(cid, ok):
    results.append((cid, bool(ok)))


# C-1: concrete route minimum beats a longer direct record
d1 = shortest(3, [(0, 1, 2), (1, 2, 3), (0, 2, 10)])
record(
    "RW-036.C-1",
    d1[0][1] == F(2)
    and d1[1][2] == F(3)
    and d1[0][2] == F(5)
    and quasi_pseudo_ok(d1)
)

# C-2: bounded exhaustive check of quasi-pseudometric closure
all_ok = True
count = 0
for vals in product([None, 0, 1, 2], repeat=2):
    es = []
    if vals[0] is not None:
        es.append((0, 1, vals[0]))
    if vals[1] is not None:
        es.append((1, 0, vals[1]))
    mm = shortest(2, es)
    count += 1
    if not quasi_pseudo_ok(mm):
        all_ok = False

pairs3 = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]
for vals in product([None, 0, 1], repeat=6):
    es = []
    for idx in range(6):
        if vals[idx] is not None:
            u, v = pairs3[idx]
            es.append((u, v, vals[idx]))
    mm = shortest(3, es)
    count += 1
    if not quasi_pseudo_ok(mm):
        all_ok = False
record("RW-036.C-2", all_ok and count == 745)

# C-3: same one-way observation admits asymmetric and symmetric realizations
d_asym = [[F(0), F(2)], [F(3), F(0)]]
d_sym = [[F(0), F(2)], [F(2), F(0)]]
record(
    "RW-036.C-3",
    quasi_pseudo_ok(d_asym)
    and quasi_pseudo_ok(d_sym)
    and d_asym[0][1] == F(2)
    and d_sym[0][1] == F(2)
    and d_asym[0][1] != d_asym[1][0]
    and d_sym[0][1] == d_sym[1][0]
)

# C-4: same A-B and A-C observations admit zero B-C and positive B-C
d_zero = [
    [F(0), F(2), F(2)],
    [F(2), F(0), F(0)],
    [F(2), F(0), F(0)],
]
d_one = [
    [F(0), F(2), F(2)],
    [F(2), F(0), F(1)],
    [F(2), F(1), F(0)],
]
record(
    "RW-036.C-4",
    quasi_pseudo_ok(d_zero)
    and quasi_pseudo_ok(d_one)
    and not strict_metric_ok(d_zero)
    and strict_metric_ok(d_one)
    and d_zero[0][1] == F(2)
    and d_zero[0][2] == F(2)
    and d_one[0][1] == F(2)
    and d_one[0][2] == F(2)
)

# C-5: zero cycle gives route distance zero between distinct marks
d5 = shortest(2, [(0, 1, 0), (1, 0, 0)])
record(
    "RW-036.C-5",
    quasi_pseudo_ok(d5)
    and d5[0][1] == F(0)
    and d5[1][0] == F(0)
    and not strict_metric_ok(d5)
)

# C-6: comparison of direct path and composite path
d6 = shortest(3, [(0, 1, 3), (0, 2, 1), (2, 1, 1)])
direct = F(3)
composite = F(1) + F(1)
diff = direct - composite
record(
    "RW-036.C-6",
    d6[0][1] == composite
    and diff == F(1)
    and diff > F(0)
    and quasi_pseudo_ok(d6)
)

# C-7: subdivision preserves old-vertex route minima
old = shortest(3, [(0, 1, 2), (1, 2, 4), (0, 2, 7)])
new = shortest(4, [(0, 3, 1), (3, 1, 1), (1, 2, 4), (0, 2, 7)])
same = True
for i in [0, 1, 2]:
    for j in [0, 1, 2]:
        if old[i][j] != new[i][j]:
            same = False
record(
    "RW-036.C-7",
    same and quasi_pseudo_ok(old) and quasi_pseudo_ok(new)
)

# C-8: identical Q data with identity/swap state maps have same duration route minima
q_graph_a = [(0, 1, 0), (0, 1, 0)]
state_maps_a = ["id", "id"]
q_graph_b = [(0, 1, 0), (0, 1, 0)]
state_maps_b = ["id", "swap"]
da = shortest(2, q_graph_a)
db = shortest(2, q_graph_b)
record(
    "RW-036.C-8",
    state_maps_a != state_maps_b
    and da == db
    and quasi_pseudo_ok(da)
    and quasi_pseudo_ok(db)
)

# C-9: positive closed-sequence residual survives route minimization
cycle_edges = [(0, 1, 1), (1, 2, 1), (2, 0, 1)]
cycle_residual = F(1) + F(1) + F(1)
d9 = shortest(3, cycle_edges)
record(
    "RW-036.C-9",
    cycle_residual == F(3)
    and cycle_residual != F(0)
    and d9[0][0] == F(0)
    and quasi_pseudo_ok(d9)
)

# C-10 negative control: d(B,C)=5 must violate the triangle inequality
d_bad = [
    [F(0), F(2), F(2)],
    [F(2), F(0), F(5)],
    [F(2), F(5), F(0)],
]
d_negative = [[F(0), F(1)], [F(-1), F(0)]]
negative_control_passed = (
    not quasi_pseudo_ok(d_bad)
    and not quasi_pseudo_ok(d_negative)
)
record("RW-036.NEG-1", negative_control_passed)

failed = False
for cid, ok in results:
    if ok:
        print("CHECK " + cid + ": PASS")
    else:
        print("CHECK " + cid + ": FAIL")
        failed = True

if failed:
    sys.exit(1)
```

```lean
-- UNEXECUTED Lean sketch. Not CHECKED and not executable in this run.
import Mathlib.Data.Rat.Defs

structure ExtQ where
  finite : Bool
  val : Rat

def ExtQ.infinity : ExtQ := { finite := false, val := 0 }
def ExtQ.zero : ExtQ := { finite := true, val := 0 }

-- A finite quasi-pseudometric matrix with optional entries would be encoded as
-- Option Rat.  The following states only the intended propositional surface.
def TriangleInequality {n : Nat} (d : Nat → Nat → Option Rat) : Prop :=
  ∀ i j k,
    d i i = some 0 ∧
    (∀ x, match d i j with
      | none => True
      | some v => (0 : Rat) ≤ v) ∧
    (match d i j, d i k, d k j with
      | some v, some a, some b => v ≤ a + b
      | none, some a, some b => False
      | _, _, _ => True)

-- Unproved and unexecuted sketch only:
theorem shortest_closure_triangle
    {n : Nat} (edge : Nat → Nat → Option Rat) :
    ∃ d : Nat → Nat → Option Rat, TriangleInequality d := by
  sorry
```

```json
{
  "walk": "RW-036",
  "demand": "D_RDUR: finite marks with nonnegative rational directed duration records; additive path composition; path-total comparisons by rational difference and sign; preservation of closed-sequence residuals without forcing zero; invariance under relabeling and weight-preserving subdivision; expose minimum route duration when paths exist without requiring symmetry or distinct-point positivity.",
  "existing_representation": "Finite marks with directed rational comparison records and path/cycle sums from RW-001..030, extended where needed by finite state maps modulo local bijective re-presentation from RW-031..035; Q-addition, subtraction, and total order are already available.",
  "branch_A": {
    "summary": "Restrict duration records to Q>=0, compute path sums and path-versus-path signs in Q, preserve cycle sums, and derive route minima as the finite minimum over simple paths. Compute it by Floyd-Warshall or finite path enumeration.",
    "succeeds": "yes",
    "why": "All D_RDUR operations are Q-definable. Nonnegative weights allow deletion of repeated-vertex cycles without increasing total, so finite route minima are well-defined and satisfy the directed extended quasi-pseudometric inequalities. No new representational capacity is required."
  },
  "branch_B": {
    "lost_distinction": "A symmetric metric closure loses directional asymmetry and non-shortest path residuals. Replacing Q by the route-minimum matrix loses alternative path totals, direct-versus-composite differences, and cycle residuals. Arbitrary fill-in of unrecorded pairs loses the distinction among inequivalent completions.",
    "separating_witness": {
      "s": "No Q-equal pair with unequal admitted duration demand was found; candidate underdetermination models d(B,C)=0 and d(B,C)=1 agree on all observations rather than differing on an admitted demand.",
      "t": "No valid separating pair exists for representation escape; Q-equality implies equality of all admitted path sums, signs, residuals, and route minima.",
      "q_equal": "Edge-indexed rational records and all Q path totals are equal.",
      "demand_differs": "No admitted D_RDUR value differs. Differences occur only in optional unobserved metric/pseudometric completions."
    },
    "structure": "Candidate route-minimum quasi-pseudometric carrier, candidate symmetric metric completion, or arbitrary unrecorded-pair fill. The first is definable from Q, the second erases direction, and the third is underdetermined.",
    "comparison_maps": "Q-record system maps to route-minimum matrix by finite min-plus closure. If Q is retained this is a redundant derived view; if Q is replaced the map is non-injective on non-shortest paths and cycle residuals. Symmetrization quotients directed pairs by their minimum and is not faithful when direction matters.",
    "preserved_demands": [
      "D_RDUR path composition and path comparison when Q is retained",
      "Inherited cycle sums and state-map loop-action demands when no replacement is made"
    ],
    "newly_satisfied_demands": [
      "No admitted demand beyond D_RDUR is newly satisfied",
      "Route minima become explicit as an optional derived summary"
    ],
    "assumptions": [
      "Finite mark set",
      "Nonnegative rational edge weights for durations",
      "Directed path composition semantics",
      "If a metric completion is proposed, an additional symmetry and separation assumption"
    ],
    "information_lost": "Symmetric closure loses direction; replacing Q by route minima loses all non-minimal path totals, closed-sequence residuals, and path multiplicity; arbitrary fill has no recorded justification.",
    "succeeds": "no"
  },
  "preferred_branch": "A",
  "preferred_reason": "Branch A satisfies every admitted D_RDUR clause using the existing Q representation. Branch B supplies no separating witness for an admitted demand; its surviving candidates are either definable refinements of Q or lossy/external assumptions.",
  "seats_invoked": [
    {"seat": "Begemot", "finding": "Generated route-minimum, symmetric-closure, and arbitrary-fill exploratory branches."},
    {"seat": "Koroviev", "finding": "Showed symmetry, positivity, and bilinear structure do not follow from additive duration comparisons."},
    {"seat": "Polina", "finding": "Separated additive duration from multiplicative ratio or clock-dependent duration; the latter were not silently admitted."},
    {"seat": "Annushka", "finding": "Constructed zero-cycle, subdivision, and invalid d(B,C)=5 negative controls."},
    {"seat": "Margarita", "finding": "Preserved d(B,C)=0 and d(B,C)=1 as legitimate inequivalent completions."},
    {"seat": "Yeshua", "finding": "Retained Q and made route minimum derived rather than replacing Q or symmetrizing."},
    {"seat": "The Master", "finding": "Fixed finite nonnegative rational graph hypotheses and extended arithmetic."},
    {"seat": "Jeremy", "finding": "Placed finite witnesses and bounded enumerations in the executable checker."},
    {"seat": "Abadonna", "finding": "Prevented bounded enumeration from being promoted to universal proof."},
    {"seat": "Bezdomny", "finding": "Kept prior c1..c8/E and certification residuals untouched."},
    {"seat": "Pilate", "finding": "Detected no valid escape witness and rejected metric completion as derived."},
    {"seat": "Aphranius", "finding": "Recorded that host execution and receipt are still pending."},
    {"seat": "Azazello", "finding": "Bounded enumeration to 745 finite directed cases plus explicit witnesses."},
    {"seat": "Woland", "finding": "Selected Branch A for D_RDUR and kept stronger geometry claims open or refuted as necessity claims."}
  ],
  "claims": [
    {
      "id": "RW-036.C-1",
      "status": "PROVED",
      "text": "In the finite nonnegative rational graph with edges 0->1=2, 1->2=3, 0->2=10, route minima are 2, 3, and 5 respectively for 0->1, 1->2, and 0->2.",
      "checker_covers": true
    },
    {
      "id": "RW-036.C-2",
      "status": "PROVED",
      "text": "Over the bounded tested domain of 16 two-mark and 729 three-mark nonnegative rational graphs, shortest-path closure satisfies reflexivity, nonnegativity, and the triangle inequality with extended infinity semantics.",
      "checker_covers": true
    },
    {
      "id": "RW-036.C-3",
      "status": "PROVED",
      "text": "The single observation d(A,B)=2 admits both asymmetric d(A,B)=2,d(B,A)=3 and symmetric d(A,B)=d(B,A)=2 quasi-pseudometric realizations.",
      "checker_covers": true
    },
    {
      "id": "RW-036.C-4",
      "status": "PROVED",
      "text": "Identical observations d(A,B)=2,d(A,C)=2 admit a pseudometric realization with d(B,C)=0 and a strict metric realization with d(B,C)=1.",
      "checker_covers": true
    },
    {
      "id": "RW-036.C-5",
      "status": "PROVED",
      "text": "A zero-weight directed cycle between distinct marks yields route distance zero in both directions while preserving diagonal zero, so the route-minimum structure is not automatically a strict metric.",
      "checker_covers": true
    },
    {
      "id": "RW-036.C-6",
      "status": "PROVED",
      "text": "A direct record of duration 3 and a composite path 1+1 of duration 2 have Q-comparable totals with difference 1, and the route minimum selects 2 without deleting the direct record.",
      "checker_covers": true
    },
    {
      "id": "RW-036.C-7",
      "status": "PROVED",
      "text": "Replacing an edge of weight 2 by two edges of weights 1 and 1 preserves all route minima among the old three vertices in the tested graph.",
      "checker_covers": true
    },
    {
      "id": "RW-036.C-8",
      "status": "PROVED",
      "text": "Systems with identical nonnegative Q records but different finite state maps have identical duration path sums and route minima; RW-033 state action does not create a duration separator.",
      "checker_covers": true
    },
    {
      "id": "RW-036.C-9",
      "status": "PROVED",
      "text": "A directed cycle with edge weights 1,1,1 has closed-sequence residual 3 and still has route minimum 0 from a vertex to itself along the empty path; minimization does not force the cycle residual to vanish.",
      "checker_covers": true
    },
    {
      "id": "RW-036.NEG-1",
      "status": "REFUTED",
      "text": "The completion d(B,C)=5 alongside d(A,B)=d(A,C)=2 is admissible, and negative-entry distance matrices are admissible; both are refuted by triangle or nonnegativity checks.",
      "checker_covers": true
    },
    {
      "id": "RW-036.C-10",
      "status": "PROVED",
      "text": "For every finite directed graph with nonnegative rational weights, deleting cycles from a path never increases total duration; therefore a minimum over finitely many simple paths exists when any path exists and defines a directed extended quasi-pseudometric satisfying the triangle inequality.",
      "checker_covers": false
    },
    {
      "id": "RW-036.C-11",
      "status": "PROVED",
      "text": "Every D_RDUR duration quantity is a function of the existing Q records: path sums, signs of differences, closed sums, and finite minima. Hence no Q-equal pair can be separated by an admitted duration demand.",
      "checker_covers": false
    },
    {
      "id": "RW-036.C-12",
      "status": "REFUTED",
      "text": "Every realization of the admitted duration records is necessarily a symmetric strict metric.",
      "checker_covers": true
    },
    {
      "id": "RW-036.C-13",
      "status": "REFUTED",
      "text": "The present duration records force a bilinear form, signature, connection, or tensorial structure; a finite directed quasi-pseudometric record model satisfies all admitted clauses without any such structure, while inherited state maps supply loop-action data rather than a connection law.",
      "checker_covers": false
    },
    {
      "id": "RW-036.C-14",
      "status": "OPEN",
      "text": "Whether any future admitted demand forces a symmetric strict metric, local duration ratios, independent clocks, bilinear form, signature, connection, or tensorial structure.",
      "checker_covers": false
    },
    {
      "id": "RW-036.C-15",
      "status": "ASSUMED",
      "text": "The mark set is finite, duration weights are nonnegative rationals, deterministic directed path composition is used, comparison is rational difference and sign, and optional metric completions are not part of D_RDUR.",
      "checker_covers": false
    }
  ],
  "imports_declared": [
    "Finite mark and directed rational-record framework inherited from RW-001..RW-030",
    "Finite state maps and local bijective presentation action inherited from RW-031..RW-035",
    "Ordered field arithmetic on Q as part of the existing rational-record representation",
    "Finite deterministic path semantics as an explicit modeling declaration",
    "Nonnegativity restriction for duration records as an explicit demand choice"
  ],
  "operads": [
    {
      "name": "OP-MINCLOSE",
      "scope": "Finite directed graphs with nonnegative rational weights",
      "evidence": "Compute route minima by finite simple-path reduction or Floyd-Warshall; checked in C-1, C-2, C-7.",
      "open_obligations": "Infinite graphs, negative weights, and physical interpretation remain outside scope."
    },
    {
      "name": "OP-PATHCOMPARE",
      "scope": "Pairs of directed paths with equal endpoints in a Q-weighted graph",
      "evidence": "Compare totals by Q-difference and sign in C-6.",
      "open_obligations": "Multiplicative duration ratios were not admitted."
    },
    {
      "name": "OP-OBSCOMPLETION",
      "scope": "Partial pairwise duration observations admitting metric or pseudometric extensions",
      "evidence": "C-3 and C-4 produce inequivalent completions under identical observations.",
      "open_obligations": "No selection principle among completions is currently licensed."
    }
  ],
  "antibodies": [
    {
      "name": "AB-MIN-AS-METRIC",
      "scope": "Promotion of route-minimum quasi-pseudometric data to symmetry or strict metric separation",
      "evidence": "C-3 asymmetric realization; C-5 zero distance between distinct marks.",
      "open_obligations": "Future demand for symmetry/separation must be witnessed separately."
    },
    {
      "name": "AB-UNRECORDED-FILL",
      "scope": "Claims that distances for pairs absent from observations are determined",
      "evidence": "C-4 d(B,C)=0 and d(B,C)=1 satisfy the same observations.",
      "open_obligations": "A future constraint selecting or bounding fills may change the boundary."
    },
    {
      "name": "AB-PARTIAL-METRIC",
      "scope": "Calling a partial record system a metric because one metric completion exists",
      "evidence": "The same observations also admit a pseudometric completion with distinct zero-distance marks.",
      "open_obligations": "Distinguish optional completions from derived structure."
    },
    {
      "name": "AB-FAKE-ESCAPE",
      "scope": "Claims of representation escape without a Q-equal admitted-demand separating pair",
      "evidence": "No separating pair exists for D_RDUR; route minima factor through Q.",
      "open_obligations": "Re-evaluate if RW-037 admits a genuinely new duration demand."
    }
  ],
  "residuals": [
    "Host execution receipt for the supplied checker is pending.",
    "The Lean sketch is unexecuted and not CHECKED.",
    "Necessity of symmetry, positivity, bilinear form, signature, connection, or tensors remains OPEN.",
    "Independent local clocks, multiplicative ratios, infinite graphs, and negative weights were not admitted.",
    "Prior c1..c8/E and RW-001..RW-030 certification residuals remain unresolved and unused.",
    "No physical spacetime, gauge theory, curvature, or quantum interpretation is derived."
  ],
  "next_frontier": "RW-037 should test an explicit new demand for independent local duration units or multiplicative ratio comparisons, beginning with a Q-equal separating pair; meanwhile carry forward the d(B,C)=0/1 and symmetric/asymmetric underdetermination witnesses as antibodies against metric necessity.",
  "ledger_line": "RW-036 [A_suffices; host pending]: finite nonnegative Q duration records; Q computes path sums, path-vs-path order and route-min δ. δ is directed quasi-pseudometric, not forced symmetric/separating/metric. Equal records admit d=0/1 and asym/sym completions. Bilinear/signature/connection/tensor not licensed. No escape witness."
}
```