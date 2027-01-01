## RW-034 — Curvature without importing curvature

### 1. Inherited verified state

I retain the inherited scalar comparison complex Q: finite marks, directed rational/integer comparison records, cycle sums, formal faces with declared boundaries, and cellular/cokernel invariants. I also retain the state-carrier results assigned in RW-031–RW-033: finite state sets, edge-indexed maps, ordered composition, and the distinction between scalar path data and state-transport data. The missing values c1..c8 and E remain unresolved and are irrelevant to this walk.

### 2. Newly admitted demand

D-RW034 asks for a **face-supported residual evaluation** which:

1. is computed from each declared elementary face boundary as a finite composition of its edge maps;
2. composes correctly when boundary words are concatenated;
3. is invariant in triviality and conjugacy class under basepoint or reversible gauge changes;
4. distinguishes two systems with equal scalar Q records when one face boundary acts trivially and another does not;
5. does not conflate a declared face residual with holonomy around an undeclared global hole.

This is a curvature-like, face-local holonomy defect, not a continuum curvature and not a Regge deficit.

### 3. Existing representation

The conservative representation is Q alone: incidences, scalar edge labels, formal face boundaries, scalar cycle sums, and the inherited algebraic invariants. The finite state carrier from RW-031–RW-033 is available as a licensed addition, but is not part of Q.

### 4. Conservative branch A

Branch A attempts to satisfy D-RW034 using only Q. For the separating pair below, both systems have identical marks, edge incidences, zero scalar edge labels, identical formal-face boundary, zero scalar face defect, and identical cokernel/Smith data. Every operation factoring through Q therefore sends them to equal outputs. Refining scalar face data, adding zero-labelled columns, or taking further cokernel invariants cannot separate them. Branch A fails.

### 5. Exploratory branch B

The distinction lost by Q is the ordered composition of edge-indexed state maps despite equal scalar records and even equal unordered multisets of maps. Let the state set be `{0,1,2}`, let composition be function composition, and let traversal of `e1` then `e2` mean the total map `f2 o f1`.

Take one vertex with three directed loop edges `e0,e1,e2` and one declared face F with boundary `e0+e1+e2`. All scalar edge labels are 0 in both systems. Let

- A = transposition (01),
- B = transposition (12),
- C = A o B.

Define system s by `(A,B,C)` and system t by `(A,C,B)`. Both systems have the same unordered multiset `{A,B,C}`. In s, the boundary product is `C o B o A = id`. In t, the boundary product is `B o C o A`, a nonidentity 3-cycle.

Branch B proposes the following operation on top of the already admitted state carrier: for a declared face boundary word `w=(g1,...,gk)`, define `H_F = gk o ... o g1`, and record its identity class or, for reversible maps, its conjugacy class. This is localized to F and compositional along boundary words. It introduces no new state carrier beyond RW-031–RW-033 and no geometric structure.

Comparison maps: forgetting the state maps gives the Q map; changing basepoint or applying vertex gauges conjugates `H_F`; subdividing an edge replaces its map by a composition without changing the boundary product. Preserved demands include the scalar Q data and RW-031–RW-033 ordered transport distinctions. The new demand D-RW034 is satisfied. Projection to a conjugacy class loses the exact based permutation and the pointwise state trajectory.

### 6. Minimal separating witness

The three-edge one-vertex pair s,t above is the separating witness. It is smaller than the four-edge example using only two transpositions and additionally preserves the unordered multiset of state maps. In the restricted case of a two-edge loop with the same two permutations in opposite orders, if one product is the identity then the two permutations are inverses, so the reversed product is also the identity; thus two edges do not suffice in that restricted same-multiset reversible case. No universal minimality claim is made.

### 7. Adversarial review

The main witness proves only that Q cannot distinguish these two systems and that the displayed state-map evaluation can. It does not prove that every possible representation needs permutations, three states, or invertibility; necessity remains OPEN.

A nontrivial closed-loop action does not by itself establish a nonzero face residual. Consider one vertex with loop edges a,b and a declared face whose boundary is a. Assign a to the identity and b to a nonidentity transposition. The declared face residual is trivial, while the loop b has nontrivial holonomy. Its cellular boundary vector `(0,1)` is not in the integer span of the face boundary `(1,0)`, so it is a global topological obstruction, not a declared local face defect. Attaching a new formal face with boundary b does not change the edge maps, but reclassifies the same holonomy as a face-supported residual. Thus local-versus-global is presentation-dependent unless the elementary face presentation is fixed.

Face decomposition is also a presentation artifact. In a four-vertex disk with outer edges all identity and diagonal d mapped to a transposition, the outer face boundary acts trivially, while splitting along d gives two triangular face boundaries each acting by a nontrivial transposition. Subdividing d into two edges whose composition equals the original map preserves the boundary product. Reversible gauge changes conjugate the boundary product and preserve triviality and conjugacy class. None of these facts license a continuum connection, metric, curvature, or deficit-angle interpretation.

### 8. Exact mathematical claims and hypotheses

The finite claims below are supported by the accompanying checker, subject to the host receipt. General compositional identities are proved directly from function composition. No unexecuted Lean is claimed. Hypotheses are explicit: a fixed declared finite face presentation, finite state carrier, total edge maps, and the sequential composition convention. Basepoint-independent conjugacy uses bijective edge maps; for arbitrary noninvertible maps only based equality and restricted semigroup-conjugacy are available.

### 9. Lean formalization

No Lean formalization is supplied in this run. Any Lean would be UNEXECUTED and is therefore omitted rather than mislabelled.

### 10. Executable finite checker

The checker tests the Q equality, the main identity/nonidentity witness, conjugacy invariance on all six bijections of three tokens, compositionality, the global-hole counterexample and negative control, face attachment, split-face presentation dependence, and subdivision invariance.

### 11. Verification receipts

No host execution receipt exists at generation time. The checker is supplied below; only the host can issue CHECK/PASS receipts. Lean is unavailable.

### 12. Newly discovered operads

OP-LOCALIZE: construct a face-indexed boundary-word residual on a fixed elementary face presentation. Its scope is finite reversible comparison systems; obligations include noninvertible carriers and canonical face-basis questions.

OP-PRESENTATION-TEST: compare attaching, splitting, or subdividing faces while preserving edge maps and total boundary products.

### 13. Newly discovered antibodies

AB-HOLONOMY-IS-NOT-CURVATURE: reject promotion of nonzero loop holonomy to a local face residual without a declared face boundary. Witness: the one-vertex bouquet with face a and holonomy on b.

AB-FACE-BASIS-DEPENDENCE: reject treating the list of elementary face residuals as invariant under unreported changes of face presentation. Witness: split-disk identity outer product versus two nontrivial triangle products.

### 14. Remaining residuals

Necessity and uniqueness across arbitrary representations remain OPEN. Noninvertible edge maps lack general basepoint conjugation. Nonabelian face residuals do not have an additive law. Choice of elementary faces is not canonical without an external presentation. The checker is finite and bounded. Inherited c1..c8 and E remain unresolved. No metric, geometric curvature, Regge deficit, gauge theory, or quantum claim is licensed.

### 15. Next research frontier

RW-035 should investigate whether adjacent face residuals admit a coherent comparison independent of diagonal choice and basepoint without importing higher geometry, and whether noninvertible carriers require an explicitly new structure. It should also test whether a quotient by the normal closure of trivial face words is needed, rather than assuming an additive curvature object.

```python
# CHECKER
import sys
import itertools

I = (0, 1, 2)

def comp(p, q):
    return (p[q[0]], p[q[1]], p[q[2]])

def inv(p):
    r = [0, 0, 0]
    for i in range(3):
        r[p[i]] = i
    return (r[0], r[1], r[2])

def seq_prod(maps):
    total = I
    for f in maps:
        total = comp(f, total)
    return total

def conjugate(g, p):
    return comp(g, comp(p, inv(g)))

A = (1, 0, 2)   # (01)
B = (0, 2, 1)   # (12)
C = comp(A, B)  # A o B

def check_c1():
    q_s = (1, ((0, 0), (0, 0), (0, 0)), (0, 0, 0), ((0, 1, 2),))
    q_t = (1, ((0, 0), (0, 0), (0, 0)), (0, 0, 0), ((0, 1, 2),))
    multiset_s = sorted([A, B, C])
    multiset_t = sorted([A, C, B])
    return q_s == q_t and multiset_s == multiset_t

def check_c2():
    h_s = seq_prod([A, B, C])
    h_t = seq_prod([A, C, B])
    return h_s == I and h_t != I and h_t in ((1, 2, 0), (2, 0, 1))

def check_c4():
    perms = list(itertools.permutations(range(3)))
    h_t = seq_prod([A, C, B])
    for p in perms:
        for g in perms:
            cp = conjugate(g, p)
            if (p == I) != (cp == I):
                return False
    for g in perms:
        cg = conjugate(g, h_t)
        if cg == I or cg not in ((1, 2, 0), (2, 0, 1)):
            return False
    return True

def check_c5():
    perms = list(itertools.permutations(range(3)))
    for p in perms:
        for q in perms:
            for r in perms:
                direct = seq_prod([p, q, r])
                split1 = seq_prod([p, q])
                recomposed = comp(r, split1)
                if direct != recomposed:
                    return False
                left = seq_prod([p, q])
                right = seq_prod([q, r])
                if seq_prod([p, q, r]) != comp(right, p):
                    return False
    return True

def check_c6_negative_control():
    # Bouquet: one vertex, loop a with identity, loop b with B;
    # only a is the boundary of a declared face.
    face_a = seq_prod([I])
    loop_b = seq_prod([B])
    a_vec = (1, 0)
    b_vec = (0, 1)
    determinant = a_vec[0] * b_vec[1] - a_vec[1] * b_vec[0]
    # Refutes: nonzero loop holonomy implies a nonzero declared-face residual.
    return face_a == I and loop_b != I and determinant != 0

def check_c7():
    face_a = seq_prod([I])
    loop_b = seq_prod([B])
    a_vec = (1, 0)
    b_vec = (0, 1)
    determinant = a_vec[0] * b_vec[1] - a_vec[1] * b_vec[0]
    return face_a == I and loop_b != I and determinant == 1

def check_c8():
    edge_maps_before = [I, B]
    edge_maps_after = [I, B]
    face_residuals_after_attachment = [seq_prod([I]), seq_prod([B])]
    return (
        edge_maps_before == edge_maps_after
        and face_residuals_after_attachment[0] == I
        and face_residuals_after_attachment[1] != I
    )

def check_c9():
    # Outer square edges all identity; diagonal d has A.
    # Split into two triangles using d and reverse(d).
    f1 = seq_prod([I, I, inv(A)])
    f2 = seq_prod([A, I, I])
    outer = seq_prod([I, I, I, I])
    return outer == I and f1 == A and f2 == A and f1 != I and f2 != I

def check_c10():
    # Split diagonal map A into h then k with k o h = A.
    h = B
    k = comp(A, inv(h))
    forward = seq_prod([h, k])
    reverse = seq_prod([inv(k), inv(h)])
    return forward == A and reverse == inv(A)

def check_q_sensitivity():
    q_s = (1, ((0, 0), (0, 0), (0, 0)), (0, 0, 0), ((0, 1, 2),))
    q_perturbed = (1, ((0, 0), (0, 0), (0, 0)), (1, 0, 0), ((0, 1, 2),))
    return q_s != q_perturbed

tests = [
    ("RW034.C-1", check_c1),
    ("RW034.C-2", check_c2),
    ("RW034.C-4", check_c4),
    ("RW034.C-5", check_c5),
    ("RW034.C-6", check_c6_negative_control),
    ("RW034.C-7", check_c7),
    ("RW034.C-8", check_c8),
    ("RW034.C-9", check_c9),
    ("RW034.C-10", check_c10),
    ("RW034.C-NEGQ", check_q_sensitivity),
]

failed = False
for name, fn in tests:
    try:
        ok = bool(fn())
    except Exception:
        ok = False
    if ok:
        print("CHECK " + name + ": PASS")
    else:
        print("CHECK " + name + ": FAIL")
        failed = True

if failed:
    sys.exit(1)
```

```json
{
  "walk": "RW-034",
  "demand": "D-RW034: define a finite, compositional, face-supported residual from declared face boundary words; distinguish Q-equal systems whose face boundary actions are trivial versus nontrivial; and separate face residual, global loop holonomy, and presentation artifacts without importing geometry.",
  "existing_representation": "Inherited scalar Q: finite marks, directed scalar comparison records, cycle sums, declared formal-face boundaries, and cellular/cokernel invariants. The finite state carrier and ordered composition from RW-031 through RW-033 are licensed additions but not part of Q.",
  "branch_A": {
    "summary": "Use only Q, scalar face defects, cycle sums, added scalar columns, and Smith/cokernel invariants.",
    "succeeds": "no",
    "why": "The two separating systems have identical Q data and identical scalar face defect 0. Every operation factoring through Q sends them to equal outputs."
  },
  "branch_B": {
    "lost_distinction": "Q loses the ordered composition of edge-indexed state maps even when the scalar data and the unordered multiset of maps agree.",
    "separating_witness": {
      "s": "One vertex, three loop edges e0,e1,e2, one face boundary e0+e1+e2, scalar labels all 0, state maps (A,B,C).",
      "t": "Same Q data, state maps (A,C,B), where A and B are distinct transpositions on three states and C=A composed with B.",
      "q_equal": "Same vertex, edge incidences, zero scalar labels, same face boundary, same unordered map multiset {A,B,C}; all Q invariants coincide.",
      "demand_differs": "Boundary product in s is the identity; boundary product in t is a nonidentity 3-cycle."
    },
    "structure": "For each declared face boundary word, compose its edge maps sequentially and record identity class, or conjugacy class when maps are reversible. This reuses the RW-031 through RW-033 finite state carrier and adds only face-boundary evaluation.",
    "comparison_maps": "Forget state maps to Q; basepoint or reversible gauge changes conjugate the boundary product; edge subdivision replaces a map by a composition with the same total product.",
    "preserved_demands": [
      "All inherited scalar Q comparisons and formal-face boundaries",
      "RW-031 ordered loop-action distinction",
      "RW-032 ordered sequence distinction",
      "RW-033 edge-indexed state-transport distinction"
    ],
    "newly_satisfied_demands": [
      "Face-supported residual evaluation",
      "Distinction of Q-equal identity versus nonidentity face boundary actions",
      "Separation of declared face residual from undeclared global-loop holonomy"
    ],
    "assumptions": [
      "A fixed finite declared elementary face presentation",
      "Finite state set with total edge maps and sequential composition convention",
      "Bijectivity of edge maps when basepoint-independent conjugacy is required",
      "Triviality or conjugacy class, not exact based element, is the relevant invariant"
    ],
    "information_lost": "Passing from exact based boundary permutations to conjugacy classes loses the based element and pointwise state trajectory; retaining Q alongside the maps loses no prior scalar data.",
    "succeeds": "yes"
  },
  "preferred_branch": "B",
  "preferred_reason": "Branch A provably factors through Q and cannot separate the witness. Branch B uses an already licensed finite state carrier, satisfies the new face-local demand, and introduces no geometric or continuum structure. Necessity and uniqueness are not claimed.",
  "seats_invoked": [
    {"seat": "Begemot", "finding": "Generated the three-edge identity/nonidentity witness and the split-face and subdivision variants."},
    {"seat": "Koroviev", "finding": "Attacked any inference from nonzero loop holonomy to local face curvature and rejected necessity claims."},
    {"seat": "Polina", "finding": "Reframed curvature as presentation-dependent face-supported residual rather than an imported geometric object."},
    {"seat": "Annushka", "finding": "Constructed the bouquet counterexample, split-face artifact, subdivision test, and scalar perturbation negative control."},
    {"seat": "Margarita", "finding": "Compared the Q-only and state-map branches against the identical demand and preserved legitimate alternatives."},
    {"seat": "Yeshua", "finding": "Retained Q data alongside state maps so no previously verified invariant was destroyed."},
    {"seat": "The Master", "finding": "Formalized sequential composition, conjugacy hypotheses, and the Q-factor obstruction."},
    {"seat": "Jeremy", "finding": "Demanded a finite executable checker for every exhibited witness."},
    {"seat": "Abadonna", "finding": "Blocked promotion of finite three-token tests into universal necessity or classification."},
    {"seat": "Bezdomny", "finding": "Preserved the unresolved inherited c1..c8 and E and the failure of Q-only branch."},
    {"seat": "Pilate", "finding": "Detected the risk of hiding the presentation dependence of face attachment and face splitting."}
  ],
  "claims": [
    {
      "id": "RW034.C-1",
      "status": "CHECKED",
      "text": "The main systems s and t have identical declared Q data and the same unordered multiset of state maps.",
      "checker_covers": true
    },
    {
      "id": "RW034.C-2",
      "status": "CHECKED",
      "text": "Under sequential composition, the declared face boundary product is the identity in s and a nonidentity 3-cycle in t.",
      "checker_covers": true
    },
    {
      "id": "RW034.C-3",
      "status": "PROVED",
      "text": "Every operation depending only on Q maps Q-equal systems to equal outputs, so no Q-only operation can separate s and t.",
      "checker_covers": false
    },
    {
      "id": "RW034.C-4",
      "status": "CHECKED",
      "text": "On the six bijections of three tokens, conjugation by any bijection preserves identity versus nonidentity and maps nonidentity 3-cycles among nonidentity 3-cycles.",
      "checker_covers": true
    },
    {
      "id": "RW034.C-5",
      "status": "CHECKED",
      "text": "Sequential boundary products compose associatively: a path followed by another has total map equal to the second total composed after the first.",
      "checker_covers": true
    },
    {
      "id": "RW034.C-6",
      "status": "REFUTED",
      "text": "Every closed loop with nontrivial holonomy yields a nonzero declared elementary-face residual.",
      "checker_covers": true
    },
    {
      "id": "RW034.C-7",
      "status": "CHECKED",
      "text": "In the one-vertex bouquet with declared face boundary a, edge a trivial and edge b nontrivial, the declared face residual is trivial while the nonboundary loop b has nontrivial holonomy; the boundary vectors are linearly independent over the rationals and hence b is not an integer multiple of a.",
      "checker_covers": true
    },
    {
      "id": "RW034.C-8",
      "status": "CHECKED",
      "text": "Attaching a new declared face with boundary b leaves all edge maps unchanged while reclassifying b's nontrivial holonomy as a declared face residual.",
      "checker_covers": true
    },
    {
      "id": "RW034.C-9",
      "status": "CHECKED",
      "text": "In the four-vertex disk with trivial outer edges and transposition diagonal, the single outer face acts trivially, while the split presentation has two triangular faces each acting nontrivially.",
      "checker_covers": true
    },
    {
      "id": "RW034.C-10",
      "status": "CHECKED",
      "text": "Splitting an edge map into two maps whose composition equals the original preserves the forward and reverse boundary products exactly.",
      "checker_covers": true
    },
    {
      "id": "RW034.C-11",
      "status": "OPEN",
      "text": "Whether every representation satisfying the face-local demand must use a finite state carrier, permutations on three or more states, or an equivalent non-compositional structure remains undetermined.",
      "checker_covers": false
    },
    {
      "id": "RW034.C-12",
      "status": "ASSUMED",
      "text": "The finite state set, declared elementary faces, sequential composition convention, and identity-or-conjugacy residual criterion are supplied definitions rather than consequences of the inherited scalar Q calculus.",
      "checker_covers": false
    },
    {
      "id": "RW034.C-13",
      "status": "OPEN",
      "text": "Basepoint-independent conjugation for arbitrary noninvertible total maps and universal minimality of the three-edge witness remain unresolved.",
      "checker_covers": false
    }
  ],
  "imports_declared": [
    "Finite state carrier and ordered map semantics from RW-031 through RW-033",
    "Declared formal-face boundary structure from the inherited Q calculus",
    "Choice of identity-or-conjugacy residual criterion and fixed elementary-face presentation",
    "No continuum connection, metric, Regge deficit, gauge theory, or quantum structure was imported"
  ],
  "operads": [
    {
      "name": "OP-LOCALIZE",
      "scope": "Finite reversible comparison systems with a fixed declared elementary face presentation.",
      "evidence": "Main three-edge witness and bouquet counterexample.",
      "open_obligations": "Noninvertible carriers; canonical choice of elementary faces; behavior under arbitrary face refinements."
    },
    {
      "name": "OP-PRESENTATION-TEST",
      "scope": "Attaching, splitting, or subdividing faces while retaining edge maps.",
      "evidence": "Bouquet face attachment and split-disk and edge-subdivision examples.",
      "open_obligations": "General invariance statements under arbitrary cellular presentations."
    },
    {
      "name": "OP-COMPARE",
      "scope": "Compare conservative Q-only and state-augmented branches against D-RW034.",
      "evidence": "Q-factor proof and separating witness.",
      "open_obligations": "Compare against other non-state representations."
    },
    {
      "name": "OP-COUNTERMODEL",
      "scope": "Refute nontrivial-holonomy-to-local-residual inference and face-basis invariance claims.",
      "evidence": "Bouquet and split-disk witnesses.",
      "open_obligations": "Additional countermodels for nonabelian gluing and noninvertible maps."
    },
    {
      "name": "OP-FORGET",
      "scope": "Determine information discarded by conjugacy-class projection and by Q forgetting.",
      "evidence": "Exact based permutation versus conjugacy class distinction.",
      "open_obligations": "Exact forgetting map for general semigroups."
    }
  ],
  "antibodies": [
    {
      "name": "AB-HOLONOMY-IS-NOT-CURVATURE",
      "scope": "Reject inferring a local face residual from nonzero loop holonomy alone.",
      "evidence": "One-vertex bouquet with trivial declared face a and nontrivial nonboundary loop b.",
      "open_obligations": "Distinguish other global versus local obstructions in richer presentations."
    },
    {
      "name": "AB-FACE-BASIS-DEPENDENCE",
      "scope": "Reject treating the elementary-face residual list as invariant without fixing the face presentation.",
      "evidence": "Outer trivial face versus two nontrivial split triangles.",
      "open_obligations": "Determine invariant formulations under allowed face moves."
    },
    {
      "name": "AB-FAKE-ESCAPE",
      "scope": "Prevent claiming a new primitive when reusing the RW-031 through RW-033 state carrier.",
      "evidence": "Branch B adds only boundary-word evaluation, not a new carrier.",
      "open_obligations": "None for this walk."
    },
    {
      "name": "AB-NECESSITY",
      "scope": "Prevent promoting the successful three-token construction into universal necessity.",
      "evidence": "C-RW034-11 remains OPEN.",
      "open_obligations": "Representation classification across arbitrary carriers."
    },
    {
      "name": "AB-IMPORT",
      "scope": "Reject continuum curvature, Regge deficit, gauge, or metric imports.",
      "evidence": "All quantities are finite word products and declared face boundaries.",
      "open_obligations": "None; any later geometric interpretation would require new justification."
    },
    {
      "name": "AB-UNDERDETERMINATION",
      "scope": "Require consideration of inequivalent realizations and presentation changes.",
      "evidence": "Bouquet, attachment, splitting, and subdivision examples.",
      "open_obligations": "Additional noninvertible and higher-cell realizations."
    }
  ],
  "residuals": [
    "No host execution receipt exists at generation time; the supplied checker must be run by the host.",
    "Necessity and uniqueness of a finite-state or three-token representation remain OPEN.",
    "Basepoint-independent conjugation is established only for reversible maps.",
    "Face residuals are not additive in the nonabelian case.",
    "Choice of elementary faces is presentation-dependent and is not canonical without an external declaration.",
    "The checker validates finite witnesses only and does not prove a universal representation theorem.",
    "Inherited c1..c8 and E remain unresolved.",
    "No metric, geometric curvature, Regge deficit, gauge, or quantum interpretation is licensed."
  ],
  "next_frontier": "RW-035: determine whether adjacent declared face residuals admit a basepoint- and diagonal-independent comparison under face refinements, whether noninvertible edge maps force a genuinely new structure, and whether quotienting by the normal closure of trivial face words is necessary rather than assuming additive curvature.",
  "ledger_line": "RW-034: equal scalar Q with one 3-edge face admits identity versus 3-cycle token boundary action; face-supported residual defined by boundary-word product modulo reversible basepoint conjugacy. Bouquet shows nonzero loop holonomy with trivial declared faces; attachment and splitting change localization. No geometric curvature; necessity OPEN; host receipt pending."
}
```