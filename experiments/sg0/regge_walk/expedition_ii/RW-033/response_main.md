## RW-033 — Transport without an ambient geometry

### 1. Inherited verified state

The inherited representation \(Q\) is a finite directed multigraph of marks and exact local comparison records \(c(u,v)\), together with sums on paths, cycle defects, attached formal faces, and integral cellular/cokernel refinements. The strongest inherited obstruction is that the recorded cycle sum can prevent a scalar potential while still admitting a cover lift.

From RW-031 and RW-032, the evaluator-assigned state also contains a genuinely additional finite-state order witness: \(Q\)-equal records can induce different ordered state actions, and two states suffice for irreversible order sensitivity while three states suffice with reversible permutations. The necessity and uniqueness of those carriers remain OPEN. In particular, no group, metric, curvature, gauge or spacetime structure is inherited.

### 2. Newly admitted demand

Let \(D_{\mathrm{TR}}\) require the following for a finite directed graph of presentations, with exact local scalar comparison labels and supplied finite local state sets at the vertices:

1. decide scalar endpoint agreement and scalar path agreement;
2. distinguish path-dependent scalar comparisons;
3. determine whether a global scalar calibration exists;
4. determine whether a proper partial scalar calibration exists;
5. whenever each directed edge is supplied with a deterministic total map between its endpoint state sets, determine whether all directed paths between the same presentations induce the same state transport.

No ambient coordinate system or geometric space is assumed. Scalar path sums and state composition are evaluated directly.

### 3. Existing representation

Under \(Q\), an edge record is a scalar \(c(u,v)\). A directed path \(P=e_1\cdots e_k\) has scalar sum
\[
c(P)=\sum_{i=1}^{k}c(e_i).
\]
A global calibration is a function \(s:V\to\mathbb Q\) satisfying
\[
c(u\to v)=s(v)-s(u)
\]
for every edge. Formal faces and cokernel/Smith refinements are functions of these scalar data. Thus every conservative operation factors through the scalar-labelled graph.

### 4. Branch A — conservative refinement

Branch A attempts to decide \(D_{\mathrm{TR}}\) using scalar path sums, cycle defects, attached faces, reduction modulo \(m\), Smith data, and appended columns. These settle the scalar parts exactly:

- endpoint agreement compares a specified direct record with a specified path sum;
- path agreement compares all directed paths with the same endpoints;
- path dependence is witnessed by two unequal path sums;
- global calibration is solvability of the linear equations \(s(v)-s(u)=c(e)\);
- partial global realizability is solvability on a proper edge subset.

However, Branch A cannot determine state-transport agreement. Two assignments can have exactly the same scalar-labelled graph and the same formal boundaries while assigning different total maps to the same edge. Every inherited scalar operation produces identical output on them. Therefore Branch A fails the full demand \(D_{\mathrm{TR}}\).

### 5. Branch B — structural exploration

Branch B supplies, for every presentation vertex \(v\), a finite state set \(S_v\), and for every directed edge \(e:u\to v\), a deterministic total map \(f_e:S_u\to S_v\). For \(P=e_1\cdots e_k\), define
\[
f_P=f_{e_k}\circ\cdots\circ f_{e_1}.
\]
Path agreement means \(f_P=f_{P'}\) pointwise whenever \(P,P'\) have the same endpoints. Reversibility and group structure are not assumed.

A global ordered lookup table \(L\) can represent the same transport only when the composition law
\[
L(ef,x)=L(f,L(e,x))
\]
holds. A bounded lookup table that violates this law is not yet a composition-respecting transport carrier; it can mimic short words while failing concatenation. When the law holds, the lookup table is equivalent to edge-indexed maps by \(f_e(x)=L(e,x)\). Thus the comparison does not silently presuppose an action group.

The forgetting map \(F\) sends a state-transport structure to its underlying scalar \(Q\)-graph. It preserves all scalar demands and discards the edge maps. The two assignments below have the same image under \(F\).

### 6. Minimal separating witnesses and the five scalar notions

Let the common \(Q\)-graph have two presentations \(p,q\) and two distinct directed parallel comparisons \(e,f:p\to q\), both with scalar label \(0\), and no formal faces. Then scalar endpoint sum and path sum both equal \(0\), and every constant potential calibrates it.

Attach states \(S_p=S_q=\{0,1\}\):

- \(s\): \(f_e=f_f=\mathrm{id}\);
- \(t\): \(f_e=\mathrm{id}\), \(f_f=(0\ 1)\).

Both assignments have the same \(Q\). In \(s\), the two paths agree; in \(t\), starting from \(0\), they end at \(0\) and \(1\). Under the convention that comparisons are between distinct marks, this uses two vertices, two paths and two states and is minimal: one path gives no path comparison, and one state makes all total maps identical. If self-comparisons are allowed, one vertex, one loop of scalar \(0\), and the empty path also separate.

The five scalar notions are separated by finite examples:

1. **Endpoint agreement without path agreement.** Vertices \(A,B,C\), with scalar edges
   \[
   A\to B:1,\quad A\to C:1,\quad C\to B:0,\quad B\to C:2.
   \]
   The direct \(A\to B\) record \(1\) equals the path \(A\to C\to B\) sum \(1+0=1\). But from \(B\) to \(C\), the direct path has sum \(2\), while \(B\to C\to B\to C\) has sum \(2+0+2=4\).

2. **Directed path agreement without global calibration.** Four vertices \(0,1,2,3\) and edges
   \[
   0\to2:0,\quad 0\to3:0,\quad 1\to2:0,\quad 1\to3:1.
   \]
   Vertices \(2,3\) have no outgoing edges and there are no parallel edges. Hence every directed path between the same ordered pair is unique, so directed path agreement holds vacuously. Yet the equations force \(s(2)=s(0)\), \(s(3)=s(0)\), \(s(2)=s(1)\), and \(s(3)=s(1)+1\), a contradiction. This example shows why checking only directed cycles is insufficient for global calibration on a non-strongly-connected orientation.

3. **Path-dependent comparison.** Two parallel edges \(A\to B\) of scalar labels \(0\) and \(2\) give unequal sums between the same endpoints, hence no global calibration.

4. **Global calibration.** The triangle
   \[
   0\to1:1,\quad 1\to2:1,\quad 0\to2:2
   \]
   admits \(s(0)=0,s(1)=1,s(2)=2\); both paths from \(0\) to \(2\) sum to \(2\).

5. **Partial global realizability.** The alternating four-cycle above is not globally calibratable, but deleting any one of its four edges leaves an underlying tree and hence a calibratable three-edge system. Thus every proper three-edge support works while the full system fails. Multiple maximal proper supports exist, so no unique “partial calibration” is selected without an extra criterion.

Consequently, scalar transport is already available from \(Q\) as path summation and potential difference when calibration succeeds, and as a recorded defect when it fails. State transport does not emerge from scalar records: it must be supplied externally as maps (or an equivalent composition-respecting lookup structure).

### 7. Adversarial review

Koroviev attacked the inference from “no directed parallel-path discrepancy” to “global calibration”; the alternating four-cycle refutes it. Annushka supplied the minimal finite counterexamples. Abadonna rejected any claim that the bounded examples establish universal impossibility. Margarita retained both scalar and map carriers and distinguished sufficiency from necessity. Pilate required explicit negative controls: the alternating cycle must fail calibration, and the two state maps must fail agreement. Jeremy demanded executable finite checks. Begemot generated the edge-map and lookup alternatives. Woland selected Branch B for the full demand \(D_{\mathrm{TR}}\), while recording that necessity of any particular carrier remains OPEN.

### 8. Exact mathematical claims and hypotheses

The claims below assume only finite directed multigraphs, exact rational/integer scalar labels, and—in Branch B—supplied finite state sets with total deterministic edge maps and the stated composition convention. No reversibility, commutativity, group structure, metric or geometry is assumed.

### 9. Lean formalization

No Lean file is supplied. Lean is unexecuted in this run.

### 10. Executable finite checker

The checker below tests the parallel-edge separating witness, the endpoint/path-dependent example, the directed-path-versus-calibration counterexample, partial realizability, a positive calibrated triangle, and two negative controls.

### 11. Verification receipts

No host execution receipt is yet available at generation time. The single checker block is designed to be run by the host; no claim of host execution is made here.

### 12. Operads used

OP-SEPARATE, OP-COMPARE, OP-COUNTERMODEL and OP-FORGET are reused. No genuinely new operad is asserted. The finite checks do not exhaust arbitrary representation domains.

### 13. Antibodies retained or discovered

Retained: AB-BASIN, AB-FAKE-ESCAPE, AB-NECESSITY, AB-UNDERDETERMINATION, AB-IMPORT. Newly isolated: AB-SCALAR-AS-MAP prevents promotion of scalar path agreement to state-transport agreement; AB-DIRECTED-PATH-GLOBAL prevents promotion of directed path uniqueness to global calibration without checking weakly oriented cycles.

### 14. Remaining residuals

Universal necessity and uniqueness of a finite-map carrier remain OPEN. No claim is made that every possible representation must contain maps on exactly two or more states. Partial calibration is underdetermined without a declared selection rule. The inherited missing values \(c_1,\ldots,c_8\) and \(E\) are not repaired. No host receipt is claimed here. No geometry, metric, curvature, gauge or quantum interpretation is licensed.

### 15. Next research frontier

RW-034 should test whether loop actions alone reconstruct all local transports when the graph is strongly connected, and should compare reversible and irreversible carriers on longer words without adding a group assumption. It should also formulate a selection criterion for maximal partially calibratable supports and separate inability to transport from ambiguity of the supplied presentation.

```python
# CHECKER
import sys
from fractions import Fraction


def consistent(n, edges):
    mat = []
    for (u, v, w) in edges:
        row = [Fraction(0) for _ in range(n + 1)]
        row[u] -= 1
        row[v] += 1
        row[n] += Fraction(w)
        mat.append(row)

    r = 0
    for c in range(n):
        piv = None
        for i in range(r, len(mat)):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        p = mat[r][c]
        mat[r] = [x / p for x in mat[r]]
        for i in range(len(mat)):
            if i != r and mat[i][c] != 0:
                fac = mat[i][c]
                mat[i] = [
                    mat[i][j] - fac * mat[r][j]
                    for j in range(n + 1)
                ]
        r += 1
        if r == len(mat):
            break

    for row in mat:
        if all(row[j] == 0 for j in range(n)) and row[n] != 0:
            return False
    return True


def maps_equal_on_states(maps, states):
    return all(
        maps[0][x] == maps[1][x]
        for x in states
    )


results = []


def report(claim, ok):
    results.append(bool(ok))
    print("CHECK " + claim + ": " + ("PASS" if ok else "FAIL"))


# C-RW033-1: Q-parallel-edge graph has equal scalar sums and is globally calibratable.
q_edges = [(0, 1, 0), (0, 1, 0)]
ok1 = (
    consistent(2, q_edges)
    and q_edges[0][2] == q_edges[1][2] == 0
)
report("C-RW033-1", ok1)

# C-RW033-2: same Q supports identity/identity and identity/swap with different path action.
maps_s = ([0, 1], [0, 1])
maps_t = ([0, 1], [1, 0])
ok2 = (
    maps_equal_on_states(maps_s, (0, 1))
    and not maps_equal_on_states(maps_t, (0, 1))
)
report("C-RW033-2", ok2)

# C-RW033-4: endpoint agreement coexists with a path-dependent comparison elsewhere.
endpoint_edges = [
    (0, 1, 1),  # A -> B
    (0, 2, 1),  # A -> C
    (2, 1, 0),  # C -> B
    (1, 2, 2),  # B -> C
]
direct_ab = endpoint_edges[0][2]
path_ab_via_c = endpoint_edges[1][2] + endpoint_edges[2][2]
direct_bc = endpoint_edges[3][2]
long_bc = endpoint_edges[3][2] + endpoint_edges[2][2] + endpoint_edges[3][2]
ok4 = (
    direct_ab == path_ab_via_c
    and direct_bc != long_bc
)
report("C-RW033-4", ok4)

# C-RW033-5: directed path agreement but no global scalar calibration.
alt_edges = [
    (0, 2, 0),
    (0, 3, 0),
    (1, 2, 0),
    (1, 3, 1),
]
outgoing = {}
for u, v, w in alt_edges:
    outgoing.setdefault(u, []).append(v)
no_parallel = all(len(vs) == len(set(vs)) for vs in outgoing.values())
sinks_have_no_exit = all(v not in outgoing for v in (2, 3))
ok5 = (
    not consistent(4, alt_edges)
    and no_parallel
    and sinks_have_no_exit
)
report("C-RW033-5", ok5)

# C-RW033-6: full alternating cycle fails, but every three-edge deletion calibrates.
all_deletions_calibrate = True
for i in range(len(alt_edges)):
    reduced = [
        e for j, e in enumerate(alt_edges)
        if j != i
    ]
    if not consistent(4, reduced):
        all_deletions_calibrate = False
ok6 = all_deletions_calibrate and not consistent(4, alt_edges)
report("C-RW033-6", ok6)

# C-RW033-7: positive calibrated triangle has equal path sums.
tri_edges = [
    (0, 1, 1),
    (1, 2, 1),
    (0, 2, 2),
]
ok7 = (
    consistent(3, tri_edges)
    and tri_edges[2][2] == tri_edges[0][2] + tri_edges[1][2]
)
report("C-RW033-7", ok7)

# C-RW033-9 negative control: the alternating four-cycle must NOT calibrate.
report("C-RW033-9", not consistent(4, alt_edges))

# C-RW033-10 negative control: the identity/swap assignment must NOT have equal path maps.
report("C-RW033-10", not maps_equal_on_states(maps_t, (0, 1)))

if not all(results):
    sys.exit(1)
```

```json
{
  "walk": "RW-033",
  "demand": "D_TR: For a finite directed graph of presentations with exact local scalar comparisons and supplied finite local state sets, distinguish scalar endpoint agreement, scalar path agreement, path-dependent comparison, global calibration and partial calibration, and decide whether all directed paths with the same endpoints induce the same deterministic state transport, without any ambient geometry.",
  "existing_representation": "Q: finite directed multigraph of marks with exact rational/integer comparison records, path sums, cycle defects, attached formal faces, and integral cellular/cokernel or Smith refinements.",
  "branch_A": {
    "summary": "Use path sums, cycle defects, formal-face boundaries, modular reductions and cokernel/Smith operations to classify scalar endpoint agreement, path agreement, global calibration and partial calibration.",
    "succeeds": "no",
    "why": "These operations decide the scalar notions, but every one factors through the scalar-labelled graph. Two state-transport assignments with identical Q but different edge maps are therefore indistinguishable, so the full demand D_TR is not met."
  },
  "branch_B": {
    "lost_distinction": "Equality of scalar path sums loses the distinction between edge actions that agree pointwise and edge actions that do not.",
    "separating_witness": {
      "s": "Two vertices p,q with two parallel scalar-0 edges e,f; assign identity on both edges to state set {0,1}.",
      "t": "The same Q graph; assign identity to e and the transposition (0 1) to f on state set {0,1}.",
      "q_equal": "Both have the same two vertices, same two directed scalar-0 comparisons, same path sums, same empty formal-face boundary, and both admit constant global calibration.",
      "demand_differs": "In s the two p-to-q paths induce the same map; in t they send state 0 to 0 and 1 respectively, so state path agreement fails."
    },
    "structure": "Supply finite state sets S_v and total deterministic maps f_e:S_u->S_v for directed edges, with path map defined by ordered composition.",
    "comparison_maps": "The forgetful map F sends a state-transport system to its underlying scalar Q graph. It preserves scalar path and calibration data and discards edge maps. A global lookup table satisfying L(ef,x)=L(f,L(e,x)) is equivalent to edge-generated maps; an arbitrary short-word table without that law is not.",
    "preserved_demands": [
      "endpoint scalar comparison",
      "scalar path agreement or dependence",
      "global scalar calibration",
      "partial scalar realizability"
    ],
    "newly_satisfied_demands": [
      "pointwise equality of transports along alternative paths",
      "composition-respecting transport under concatenation"
    ],
    "assumptions": [
      "finite local state set at each presentation vertex",
      "deterministic total edge maps",
      "ordered composition convention for paths",
      "pointwise map equality is the transport-agreement criterion"
    ],
    "information_lost": "Forgetting the maps loses which edge action reached which state. Projecting the state set further to one point also loses every nonidentity distinction.",
    "succeeds": "yes"
  },
  "preferred_branch": "B",
  "preferred_reason": "Branch A satisfies only the scalar portion of D_TR and provably cannot separate the Q-equal state-transport assignments. Branch B satisfies the full demand without importing geometry or assuming reversibility or a group. This establishes sufficiency for this demand, not universal necessity of this carrier.",
  "seats_invoked": [
    {
      "seat": "Begemot",
      "finding": "Generated the edge-map carrier and the composition-respecting lookup alternative."
    },
    {
      "seat": "Koroviev",
      "finding": "Attacked the inference from directed path uniqueness to global calibration and produced the alternating-cycle objection."
    },
    {
      "seat": "Annushka",
      "finding": "Constructed the two-vertex parallel-edge witness and the four-cycle partial-calibration example."
    },
    {
      "seat": "Abadonna",
      "finding": "Blocked promotion of bounded finite experiments into universal impossibility claims."
    },
    {
      "seat": "Pilate",
      "finding": "Required explicit negative controls for failed calibration and failed state-path agreement."
    },
    {
      "seat": "Jeremy",
      "finding": "Required an executable exact-arithmetic checker."
    },
    {
      "seat": "Margarita",
      "finding": "Kept scalar and state carriers distinct and separated sufficiency from necessity."
    },
    {
      "seat": "Woland",
      "finding": "Selected Branch B for D_TR while preserving the OPEN necessity status."
    }
  ],
  "claims": [
    {
      "id": "C-RW033-1",
      "status": "CHECKED",
      "text": "For two parallel p-to-q comparisons both labelled 0, scalar path sums agree and a constant global potential exists.",
      "checker_covers": true
    },
    {
      "id": "C-RW033-2",
      "status": "CHECKED",
      "text": "The same Q graph admits identity/identity and identity/swap total-map assignments on a two-state set; the first has equal edge-path action and the second does not.",
      "checker_covers": true
    },
    {
      "id": "C-RW033-3",
      "status": "PROVED",
      "text": "Every conservative operation factoring through Q maps Q-equal systems to equal outputs, so no such operation can separate the identity/identity and identity/swap assignments.",
      "checker_covers": false
    },
    {
      "id": "C-RW033-4",
      "status": "CHECKED",
      "text": "Endpoint agreement for one specified pair does not imply global path agreement: the three-vertex example has A-to-B direct and composite sums both 1 while B-to-C paths of sums 2 and 4 exist.",
      "checker_covers": true
    },
    {
      "id": "C-RW033-5",
      "status": "CHECKED",
      "text": "Directed path agreement does not imply global scalar calibration; the alternating four-cycle has only unique directed paths but inconsistent potential equations.",
      "checker_covers": true
    },
    {
      "id": "C-RW033-6",
      "status": "CHECKED",
      "text": "The alternating four-cycle is not globally calibratable, while deleting any single edge yields a calibratable three-edge system.",
      "checker_covers": true
    },
    {
      "id": "C-RW033-7",
      "status": "CHECKED",
      "text": "On the calibrated triangle 0->1=1, 1->2=1, 0->2=2, direct and two-edge path sums agree and equal the potential difference.",
      "checker_covers": true
    },
    {
      "id": "C-RW033-8",
      "status": "OPEN",
      "text": "Whether every representation satisfying D_TR must contain a finite state carrier, edge-indexed maps, or an equivalent composition-respecting lookup structure is not established.",
      "checker_covers": false
    },
    {
      "id": "C-RW033-9",
      "status": "REFUTED",
      "text": "The alternating four-cycle admits a global scalar potential.",
      "checker_covers": true
    },
    {
      "id": "C-RW033-10",
      "status": "REFUTED",
      "text": "The identity/swap assignment induces equal pointwise maps on all one-edge paths from p to q.",
      "checker_covers": true
    },
    {
      "id": "C-RW033-11",
      "status": "ASSUMED",
      "text": "The finite state sets, deterministic total edge-map semantics, ordered composition convention, and pointwise transport-equality criterion are supplied declarations, not consequences of Q.",
      "checker_covers": false
    }
  ],
  "imports_declared": [
    "finite directed multigraph representation from Q",
    "supplied finite local state sets",
    "deterministic total maps on those sets",
    "ordered path composition convention",
    "pointwise equality of induced maps",
    "exact rational arithmetic for scalar equation checks"
  ],
  "operads": [
    {
      "name": "OP-SEPARATE",
      "scope": "finite Q-equal systems with different path transport",
      "evidence": "The two parallel scalar-0 comparisons with identity/identity versus identity/swap actions.",
      "open_obligations": "None for this finite witness."
    },
    {
      "name": "OP-COMPARE",
      "scope": "scalar conservative branch versus edge-map branch on D_TR",
      "evidence": "Both branches compared on the same graph, scalar sums and path-agreement demand.",
      "open_obligations": "Universal representation comparison remains OPEN."
    },
    {
      "name": "OP-COUNTERMODEL",
      "scope": "inference from directed path agreement to global calibration",
      "evidence": "Alternating four-cycle with inconsistent potential equations.",
      "open_obligations": "None for the countermodel."
    },
    {
      "name": "OP-FORGET",
      "scope": "edge maps forgotten to scalar Q",
      "evidence": "Both map assignments have the same Q image.",
      "open_obligations": "Characterize all equivalences induced by further forgetting."
    }
  ],
  "antibodies": [
    {
      "name": "AB-SCALAR-AS-MAP",
      "scope": "claims that scalar path agreement proves state transport agreement",
      "evidence": "The parallel-edge Q has scalar agreement but the identity/swap assignment disagrees on state 0.",
      "open_obligations": "None for this witness."
    },
    {
      "name": "AB-DIRECTED-PATH-GLOBAL",
      "scope": "claims that absence of a directed parallel-path defect proves global calibration",
      "evidence": "The alternating four-cycle has directed path agreement and no global potential.",
      "open_obligations": "General weakly connected cycle criterion should be stated separately."
    },
    {
      "name": "AB-NECESSITY",
      "scope": "claiming the two-state map carrier is universally necessary",
      "evidence": "Only sufficiency on the exhibited demand and witness has been checked.",
      "open_obligations": "C-RW033-8 remains OPEN."
    }
  ],
  "residuals": [
    "No host execution receipt is claimed at generation time.",
    "Universal necessity and uniqueness of a finite-map or lookup carrier remain OPEN.",
    "An arbitrary bounded lookup table can mimic finitely many words without satisfying concatenation.",
    "Partial calibration has multiple maximal proper supports; no canonical choice was imposed.",
    "Directed path uniqueness is insufficient for global calibration on weakly connected orientations.",
    "Inherited missing values c1..c8 and E remain unresolved and are not repaired here.",
    "No metric, curvature, geometry, gauge or quantum interpretation is licensed."
  ],
  "next_frontier": "RW-034 should test whether loop actions alone reconstruct all local transports on strongly connected finite presentation graphs, compare reversible and irreversible carriers on longer words without assuming a group, and formulate a criterion selecting maximal partially calibratable supports.",
  "ledger_line": "RW-033 [B_justified]: 2-edge scalar-0 Q admits id/id vs id/swap state maps; scalar sums equal but path actions differ. Alternating 4-cycle has directed path agreement but no potential; every 3-edge deletion calibrates. State maps external; universal necessity OPEN; negative controls included."
}
```