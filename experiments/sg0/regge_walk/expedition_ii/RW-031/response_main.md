## RW-031 — Escape from the refinement basin

### 1. Inherited verified state

No claim from RW-001 through RW-030 has a host-issued verification receipt in this run. I take the inherited ledger only as reported mathematical content, preserving its unresolved items. In particular, the inherited representation is a finite directed comparison complex with marks, scalar directed comparison records, cycle sums, attached formal faces, and integral cellular homology/cohomology together with the reductions, SNF and subgroup tests recorded through RW-030. Earlier labels such as RW-006 and RW-018 through RW-030 remain as recorded, and the missing values c1..c8 and E are still unresolved. No metric, curvature, gauge theory, spacetime or quantum structure is inherited.

### 2. Newly admitted demand

The new operational demand is D: when a finite comparison complex is supplied with a reversible finite token transport on a second carrier, sequentially traverse two closed loops in the word "first loop, second loop, first loop reversed, second loop reversed" and decide whether the distinguished starting token is returned to itself. This tests ordering-sensitive composition of transport, not merely every additive closed-cycle sum. D is not claimed to follow from the old representation; it is admitted here precisely to probe the capacity of that representation.

### 3. Existing representation

Let Q(X) consist of: the finite mark set, directed edge incidence, scalar comparison values in Z or Q, the closed-chain boundaries of any formal faces, all face defects, and all cycle-sum, potential-existence, mod-m, SNF/cokernel and homology data derived from those data. Q contains no second carrier and no ordering-sensitive action on tokens. Two systems with identical incidence, scalar values and formal face boundaries therefore have identical Q.

### 4. Conservative branch A

Construct one common base complex X:

- marks 0, 1, 2;
- four directed edges: 0->1, 1->0, 0->2, 2->0;
- scalar comparison value 1 on every edge;
- two formal faces, one attached to the first two-edge loop and one to the second two-edge loop.

Both loops have scalar sum 2, each face has defect 2, and their commutator word has scalar sum 0. Add a second-carrier specification in two ways:

- S: the first and second loop both induce the same transposition on a three-token carrier;
- T: the first and second loops induce adjacent transpositions on that carrier.

The old representation sees X identically in S and T.

Branch A attempts only inherited operations: subdivision of edges with sum-preserving rational splits; attachment of formal faces to closed chains; appended integer columns and SNF/cokernel data; reduction modulo m; raw versus primitive normalization; and finite compositions of these. Every one of these operations is a function of Q(X). Hence S and T, having equal Q, remain equal under every such operation. In particular, the ordered commutator cannot be extracted from its zero scalar sum.

The bounded finite check covers moduli 2 through 12, appended column pairs with entries in {-1,0,1} up to two columns, and rank/gcd-minor invariants. No separating output occurs. The general factor-through argument applies to every finite composition of the listed inherited operations. Allowing an arbitrary token transition table or new semantic marks would not be conservative refinement; it would be the additional structure of Branch B.

Branch A therefore fails to satisfy D. This is a failure relative to the explicitly listed inherited operations, not a claim that every conceivable refinement of a graph fails.

### 5. Exploratory branch B

Branch B enriches the system by a finite reversible token carrier M with |M|=3 and a reversal-compatible permutation assignment to each directed edge. Reverse traversal applies the inverse permutation. Paths act by sequential composition. The new representation retains Q and adds this action.

- For S, the two loop actions commute, so the commutator word returns the distinguished token.
- For T, the two loop actions are adjacent transpositions and do not commute, so the distinguished token ends at a different token.

This distinction is invisible to Q but visible under D. A three-token carrier is the smallest reversible permutation carrier capable of a noncommuting pair: every pair of permutations of one or two tokens commutes. This establishes minimality only among reversible permutation carriers, not necessity of this form of replacement.

### 6. Minimal separating witness

The separating pair is s=(X,rho_S) and t=(X,rho_T). Its Q-images are exactly equal: same marks, same incidences, same scalar values, same formal faces, same defects and all derived old data. Under D, s returns the distinguished token while t does not. The checker verifies both the Q-equality and the token outcomes, and also rejects the bounded claim that an inherited refinement separates them.

### 7. Adversarial review

Koroviev attacks the move: equality of Q proves only that the listed conservative operations cannot separate s and t; it does not prove that every possible replacement must use permutations. Annushka confirms the token-return distinction is invariant under relabeling the three tokens and under renaming the two loops, and gives the failure on two-token permutation carriers. Margarita preserves the alternative that other finite reversible actions could also satisfy D. Polina notes that demanding commutation detection changes the observation language itself; this is recorded as an assumption, not smuggled in as inherited fact. Pilate finds no justification here for calling the distinction curvature, gauge theory, quantum mechanics or spacetime structure. Abadonna rejects any physical or geometric interpretation of the token carrier. Jeremy requires an executable finite receipt, supplied below. Aphranius notes that independent verification can only come from the host execution, not from this narrative. Woland's provisional routing selects Branch B for the next probe while leaving replacement uniqueness open.

### 8. Exact mathematical claims and hypotheses

- C-RW031-1 — PROVED. The two systems s and t have equal Q data under the stated finite complex, scalar values and formal faces. Checker-covered.
- C-RW031-2 — PROVED. Under the stipulated reversible token-action semantics, the commutator word fixes the distinguished token in s and moves it in t. Checker-covered.
- C-RW031-3 — PROVED. On the bounded family of moduli 2..12 and appended columns in {-1,0,1} up to two columns, the derived signatures are equal. Checker-covered; this is bounded exhaustion, not a universal theorem about unrelated refinements.
- C-RW031-4 — PROVED. Every permutation of one or two tokens commutes with every other such permutation, while the two explicit permutations on three tokens do not commute. Checker-covered.
- C-RW031-5 — REFUTED. The assertion that the listed bounded conservative refinements separate s and t. This is the checker's negative control. Checker-covered.
- C-RW031-6 — PROVED. Every inherited operation explicitly listed in section 4 factors through Q; hence every finite composition of those operations gives equal outputs on Q-equal systems. Not established by finite enumeration alone.
- C-RW031-7 — OPEN. Whether every representation capable of satisfying D must contain a nonabelian pair, or must specifically use reversible permutations on three or more tokens.
- C-RW031-8 — ASSUMED. The token-action interpretation of D and the second carrier are stipulated additions, not consequences of Q.

### 9. Lean formalization

No Lean block is supplied. Lean is not executed in this run, and no statement here is labelled CHECKED on the basis of an unexecuted Lean file.

### 10. Executable finite checker

The checker below constructs the two systems, verifies equality of the old representation, applies the explicit commutator word, checks the bounded conservative family, verifies the token-cardinality observation, and contains a negative control that rejects a claimed bounded separation.

### 11. Verification receipts

No host receipt is available in this response. The checker is supplied for host execution and is the sole source of an execution receipt. Therefore no claim is labelled CHECKED here; the finite claims are marked PROVED by explicit finite calculation and await host confirmation.

### 12. Operads

OP-EXPLORE is instantiated by demanding commutation-sensitive transport. OP-SEPARATE is instantiated by the two systems s,t. OP-COMPARE uses the same demand D on both branches. OP-EXHAUST is confined to the declared finite modulus/column family. OP-LIFT adds the second carrier and action. OP-FORGET identifies the projection from (Q,rho) to Q. OP-COUNTERMODEL records the open alternative replacements for D. No genuinely new operad name is asserted beyond these required specializations.

### 13. Antibodies

AB-BASIN is triggered by repeated scalar refinements that cannot express ordered composition. AB-IMPORT records that the token carrier and its action are additions, not derived structures. AB-FAKE-ESCAPE is satisfied by the explicit separating witness. AB-NECESSITY blocks any claim that permutation carriers are uniquely necessary. AB-UNDERDETERMINATION flags alternative finite actions. AB-NOVELTY prevents calling the token carrier a refinement of Q. A local specialization, AB-ABELIAN-ORDER-BLIND, rejects any inference from additive cycle sums and homology to noncommuting ordered transport; it is a scope restriction of AB-BASIN, not a new independent theorem.

### 14. Remaining residuals

- Host receipt for the checker has not yet been issued.
- Necessity and uniqueness of the proposed replacement remain OPEN.
- The class of all inequivalent finite actions satisfying D is not classified.
- The bounded finite exhaustion does not establish universal impossibility for arbitrary graph encodings that smuggle in new semantics.
- The inherited missing c1..c8 and E remain unresolved and are untouched here.
- No metric, curvature, physical geometry, gauge or quantum claim has been licensed.

### 15. Next research frontier

Carry C-RW031-1 through C-RW031-8 into RW-032. The next bounded probe should test underdetermination: compare inequivalent finite reversible and nonreversible carriers satisfying D while preserving all Q-demands, and determine whether three tokens is minimal only for permutation carriers or for a wider class. Any such comparison must keep the claims of RW-031 intact and must not promote the token carrier into geometry or physics.

```python
# CHECKER
import itertools
import math
import sys
from fractions import Fraction

ID3 = (0, 1, 2)
SWAP01 = (1, 0, 2)
SWAP12 = (0, 2, 1)

# Forward directed edges:
# 0: 0->1, 1: 1->0, 2: 0->2, 3: 2->0
EDGE_ENDPOINTS = ((0, 1), (1, 0), (0, 2), (2, 0))
SCALAR_VALUES = (1, 1, 1, 1)
FACE_BOUNDARIES = ((1, 1, 0, 0), (0, 0, 1, 1))


def inverse_perm(p):
    q = [0] * len(p)
    for i, v in enumerate(p):
        q[v] = i
    return tuple(q)


def compose(p, q):
    # Apply q first, then p.
    return tuple(p[q[i]] for i in range(len(p)))


def old_representation_signature(edge_maps):
    # The admitted old representation deliberately does not inspect edge_maps.
    return (3, EDGE_ENDPOINTS, SCALAR_VALUES, FACE_BOUNDARIES)


def apply_word(edge_maps, token):
    # loop A forward, loop B forward, loop A reverse, loop B reverse
    sequence = (
        (0, 1), (1, 1),
        (2, 1), (3, 1),
        (1, -1), (0, -1),
        (3, -1), (2, -1)
    )
    x = token
    for edge_index, direction in sequence:
        p = edge_maps[edge_index]
        if direction < 0:
            p = inverse_perm(p)
        x = p[x]
    return x


def rational_rank(matrix):
    a = [[Fraction(x) for x in row] for row in matrix]
    if not a:
        return 0
    row_count = len(a)
    col_count = len(a[0])
    rank = 0
    for col in range(col_count):
        pivot = None
        for row in range(rank, row_count):
            if a[row][col] != 0:
                pivot = row
                break
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        pv = a[rank][col]
        for j in range(col, col_count):
            a[rank][j] /= pv
        for row in range(row_count):
            if row != rank and a[row][col] != 0:
                factor = a[row][col]
                for j in range(col, col_count):
                    a[row][j] -= factor * a[rank][j]
        rank += 1
        if rank == row_count:
            break
    return rank


def matrix_signature(matrix):
    rows = len(matrix)
    cols = len(matrix[0])
    g1 = 0
    for row in matrix:
        for value in row:
            g1 = math.gcd(g1, abs(value))
    g2 = 0
    for c1 in range(cols):
        for c2 in range(c1 + 1, cols):
            for r1 in range(rows):
                for r2 in range(r1 + 1, rows):
                    det = (
                        matrix[r1][c1] * matrix[r2][c2]
                        - matrix[r1][c2] * matrix[r2][c1]
                    )
                    g2 = math.gcd(g2, abs(det))
    return (rational_rank(matrix), g1, g2)


def bounded_refinement_signatures(q_signature):
    faces = q_signature[3]
    signatures = []

    # Bounded modular reductions.
    for modulus in range(2, 13):
        reduced = tuple(tuple(value % modulus for value in row) for row in faces)
        signatures.append(("mod", modulus, reduced))

    # Bounded appended integer columns.
    possible_columns = list(itertools.product((-1, 0, 1), repeat=2))
    for column_count in (1, 2):
        for columns in itertools.product(possible_columns, repeat=column_count):
            rows = [list(faces[0]), list(faces[1])]
            for column in columns:
                rows[0].append(column[0])
                rows[1].append(column[1])
            signatures.append(
                ("matrix", column_count, matrix_signature(rows))
            )
    return tuple(signatures)


def permutations_commute_all(n):
    perms = list(itertools.permutations(range(n)))
    for p in perms:
        for q in perms:
            if compose(p, q) != compose(q, p):
                return False
    return True


# Two candidate systems differing only in hidden token transport.
maps_s = (SWAP01, ID3, SWAP01, ID3)
maps_t = (SWAP01, ID3, SWAP12, ID3)

q_s = old_representation_signature(maps_s)
q_t = old_representation_signature(maps_t)

checks = []

# C-RW031-1: equality under the old representation.
checks.append(("C-RW031-1", q_s == q_t))

# C-RW031-2: the operational demand separates the two systems.
end_s = apply_word(maps_s, 0)
end_t = apply_word(maps_t, 0)
checks.append(("C-RW031-2", end_s == 0 and end_t != 0))

# C-RW031-3: bounded inherited refinements produce equal signatures.
sig_s = bounded_refinement_signatures(q_s)
sig_t = bounded_refinement_signatures(q_t)
checks.append(("C-RW031-3", sig_s == sig_t))

# C-RW031-4: reversible permutation-carrier minimality observation.
minimal_ok = (
    permutations_commute_all(1)
    and permutations_commute_all(2)
    and not permutations_commute_all(3)
)
checks.append(("C-RW031-4", minimal_ok))

# C-RW031-5 negative control:
# The claim that some listed bounded refinement separates is rejected.
# A PASS here means that the claimed separation was successfully refused.
separating_refinement_found = (sig_s != sig_t)
checks.append(("C-RW031-5", not separating_refinement_found))

failed = False
for claim_id, ok in checks:
    print(f"CHECK {claim_id}: {'PASS' if ok else 'FAIL'}")
    if not ok:
        failed = True

if failed:
    sys.exit(1)
```

```json
{
  "walk": "RW-031",
  "demand": "D: against a finite directed comparison complex equipped with a reversible finite token action, traverse two closed loops and their reverse-commutator sequence and decide whether a distinguished token returns to itself, thereby testing ordering-sensitive composition rather than additive cycle sums alone.",
  "existing_representation": "Q records finite marks, directed edge incidence, rational or integer scalar comparison records, cycle sums, attached formal-face boundaries and defects, and all inherited mod-m, SNF, cokernel and cellular homology/cohomology data derived from them. Q contains no second carrier and no ordered token action.",
  "branch_A": {
    "summary": "Use only inherited subdivision, formal-face attachment, modular reduction, appended-column/SNF/cokernel and homology operations on the common scalar complex.",
    "succeeds": "no",
    "why": "C-RW031-1 gives Q(s)=Q(t). Every operation listed in the branch depends only on Q, so any finite composition preserves equality. C-RW031-3 checks a bounded modulus and appended-column family. The commutator scalar sum is zero in both systems and cannot see commutation."
  },
  "branch_B": {
    "lost_distinction": "Q forgets whether the two closed-loop transports commute when composed in a specified order.",
    "separating_witness": {
      "s": "The common three-mark four-edge scalar complex plus a three-token reversible action in which both loops induce the same transposition.",
      "t": "The same scalar complex plus a three-token reversible action in which the two loops induce adjacent noncommuting transpositions.",
      "q_equal": "Both have the same marks, edge incidences, scalar value 1 on every edge, two identical formal-face boundaries and defects 2,2; the checker compares the Q signatures directly.",
      "demand_differs": "For the ordered loop commutator starting at token 0, s returns to token 0 while t ends at token 1; C-RW031-2."
    },
    "structure": "A second finite token carrier M with three elements and a reversal-compatible assignment rho from directed edges to permutations in Sym(M), with reverse traversal using rho inverse and paths acting by sequential composition; the proposed representation is the pair (Q,rho).",
    "comparison_maps": "Projection pi:(X,rho)->Q(X) forgetting rho; all old operations factor through pi. The enriched representation retains Q rather than replacing it, so inclusion Q->(Q,rho) preserves old data.",
    "preserved_demands": [
      "scalar cycle sums and potential-existence tests",
      "formal-face closure and defect records",
      "inherited cellular homology and cohomology data",
      "modular, SNF, cokernel and subgroup-profile distinctions"
    ],
    "newly_satisfied_demands": [
      "D: distinguish return from nonreturn under an ordered noncommuting loop commutator"
    ],
    "assumptions": [
      "The token carrier and its reversible action are supplied additions, not derived from Q.",
      "The operational interpretation that path traversal applies maps sequentially and reverse traversal applies inverses is stipulated for D.",
      "The three-token construction is minimal only among reversible permutation carriers."
    ],
    "information_lost": "No old Q information is lost when the pair (Q,rho) is retained. Projecting back to Q discards rho and with it the commutation bit. No claim is made that rho alone preserves the face and homology data.",
    "succeeds": "yes"
  },
  "preferred_branch": "B",
  "preferred_reason": "Branch A fails under the declared inherited operations while Branch B gives an explicit finite separating witness. Branch B is selected for further investigation, not certified as uniquely necessary; C-RW031-7 remains OPEN and host verification is pending.",
  "seats_invoked": [
    {
      "seat": "Begemot",
      "finding": "Generated the conservative scalar-refinement branch and the second-carrier permutation branch on one common complex."
    },
    {
      "seat": "Koroviev",
      "finding": "Forced the claim boundary: factor-through proves failure only for the listed inherited operations, not universal impossibility or replacement necessity."
    },
    {
      "seat": "Polina",
      "finding": "Exposed that D itself introduces token-action semantics; this is now recorded as ASSUMED rather than hidden in Q."
    },
    {
      "seat": "Annushka",
      "finding": "Checks relabeling invariance and shows all reversible permutation pairs on one or two tokens commute, while a noncommuting pair exists on three."
    },
    {
      "seat": "Margarita",
      "finding": "Retains alternative finite actions satisfying D as an open underdetermination class rather than declaring the permutation witness unique."
    },
    {
      "seat": "Master",
      "finding": "Formalized the separating pair as equal Q-images with different ordered commutator outcomes."
    },
    {
      "seat": "Jeremy",
      "finding": "Supplied a finite self-contained checker with an explicit negative control and bounded conservative search."
    },
    {
      "seat": "Abadonna",
      "finding": "Rejected physical, metric, curvature, gauge or quantum interpretations of the token carrier."
    },
    {
      "seat": "Pilate",
      "finding": "Recorded Branch A failure and prevented promotion of bounded exhaustion to a universal theorem."
    },
    {
      "seat": "Aphranius",
      "finding": "Observed that no host execution receipt exists yet; no self-issued CHECKED status is allowed."
    },
    {
      "seat": "Azazello",
      "finding": "Kept the finite enumeration bounded to moduli 2 through 12 and at most two appended columns of size two with entries in {-1,0,1}."
    },
    {
      "seat": "Woland",
      "finding": "Provisionally routed to Branch B while leaving necessity, uniqueness and all host verification open."
    }
  ],
  "claims": [
    {
      "id": "C-RW031-1",
      "status": "PROVED",
      "text": "The two candidate systems have equal Q data for the declared finite marks, incidences, scalar values and formal-face boundaries.",
      "checker_covers": true
    },
    {
      "id": "C-RW031-2",
      "status": "PROVED",
      "text": "Under the stipulated sequential reversible token-action semantics, the ordered loop commutator fixes the distinguished token in s and moves it in t.",
      "checker_covers": true
    },
    {
      "id": "C-RW031-3",
      "status": "PROVED",
      "text": "For the bounded family of moduli 2 through 12 and appended columns in {-1,0,1} of length at most two, all compared rank and gcd-minor signatures are equal for s and t.",
      "checker_covers": true
    },
    {
      "id": "C-RW031-4",
      "status": "PROVED",
      "text": "Among reversible permutation carriers, all pairs commute for token sets of size one or two, whereas the explicit adjacent transpositions on three tokens do not commute.",
      "checker_covers": true
    },
    {
      "id": "C-RW031-5",
      "status": "REFUTED",
      "text": "The assertion that some refinement in the listed bounded conservative family separates s and t.",
      "checker_covers": true
    },
    {
      "id": "C-RW031-6",
      "status": "PROVED",
      "text": "Every operation in the explicitly listed inherited family depends only on Q, so every finite composition of those operations sends Q-equal systems to equal outputs.",
      "checker_covers": false
    },
    {
      "id": "C-RW031-7",
      "status": "OPEN",
      "text": "Whether every representation sufficient for demand D must contain a nonabelian pair or must specifically use reversible permutations on at least three tokens.",
      "checker_covers": false
    },
    {
      "id": "C-RW031-8",
      "status": "ASSUMED",
      "text": "The second carrier and the sequential reversible action interpretation used to evaluate D are supplied additions, not consequences of the inherited representation.",
      "checker_covers": false
    }
  ],
  "imports_declared": [
    "A finite second token carrier and reversible permutation actions are supplied by Branch B, not derived from Q.",
    "The operational interpretation of demand D as sequential application and inverse traversal is stipulated, not inherited.",
    "No geometric, metric, probabilistic, quantum or gauge container is imported."
  ],
  "operads": [
    {
      "name": "OP-EXPLORE",
      "scope": "Generate an ordering-sensitive transport demand that can distinguish Q-equivalent presentations.",
      "evidence": "Demand D and the s,t pair in RW-031.",
      "open_obligations": "Classify other independently relevant demands and inequivalent carriers."
    },
    {
      "name": "OP-SEPARATE",
      "scope": "Construct a finite separating witness for Q-equivalent systems.",
      "evidence": "C-RW031-1 and C-RW031-2; checker.",
      "open_obligations": "Host confirmation only."
    },
    {
      "name": "OP-COMPARE",
      "scope": "Compare Branch A and Branch B against the identical demand D.",
      "evidence": "Section 4, section 5 and C-RW031-6.",
      "open_obligations": "None for this bounded demand."
    },
    {
      "name": "OP-EXHAUST",
      "scope": "Exhaust only the declared modulus and appended-column family.",
      "evidence": "C-RW031-3 and C-RW031-5.",
      "open_obligations": "Do not extend this bounded result to universal impossibility."
    },
    {
      "name": "OP-LIFT",
      "scope": "Add a second carrier and reversible action licensed by the witnessed Q-factor-through failure for D.",
      "evidence": "Branch B; C-RW031-2.",
      "open_obligations": "Necessity and minimality beyond reversible permutation carriers remain open."
    },
    {
      "name": "OP-FORGET",
      "scope": "Identify what the projection from (Q,rho) to Q discards.",
      "evidence": "Commutator outcome is discarded by pi.",
      "open_obligations": "Determine all further invariants lost under other proposed carriers."
    },
    {
      "name": "OP-COUNTERMODEL",
      "scope": "Preserve alternatives to permutation-carrier necessity.",
      "evidence": "C-RW031-7 OPEN.",
      "open_obligations": "Construct inequivalent finite actions satisfying D."
    }
  ],
  "antibodies": [
    {
      "name": "AB-BASIN",
      "scope": "Detect further scalar/homological refinement that cannot express ordered noncommuting transport.",
      "evidence": "Branch A factor-through and C-RW031-6.",
      "open_obligations": "Continue monitoring later claims."
    },
    {
      "name": "AB-IMPORT",
      "scope": "Prevent treating the token carrier and its action as derived from Q.",
      "evidence": "C-RW031-8 and imports_declared.",
      "open_obligations": "None for this record."
    },
    {
      "name": "AB-FAKE-ESCAPE",
      "scope": "Require an explicit Q-equal separating pair with differing demand.",
      "evidence": "C-RW031-1 and C-RW031-2.",
      "open_obligations": "Host verification."
    },
    {
      "name": "AB-NECESSITY",
      "scope": "Block claims that three-token permutations are the unique necessary replacement.",
      "evidence": "C-RW031-7 OPEN; minimality restricted by C-RW031-4.",
      "open_obligations": "Test wider action classes."
    },
    {
      "name": "AB-UNDERDETERMINATION",
      "scope": "Retain inequivalent realizations satisfying D.",
      "evidence": "Margarita finding and OP-COUNTERMODEL.",
      "open_obligations": "Enumerate countermodels in RW-032."
    },
    {
      "name": "AB-ABELIAN-ORDER-BLIND",
      "scope": "Local specialization of AB-BASIN: reject inference from additive cycle sums and homology to ordered noncommuting transport.",
      "evidence": "Commutator scalar sum is zero while demand outcomes differ.",
      "open_obligations": "Do not extend beyond the declared transport demand."
    }
  ],
  "residuals": [
    "No host execution receipt exists yet; no claim is self-certified as CHECKED.",
    "C-RW031-7 remains OPEN: necessity and uniqueness of reversible permutation carriers are not established.",
    "The bounded enumeration is not a universal impossibility theorem for arbitrary representations that add new semantics.",
    "The inherited missing values c1..c8 and E remain unresolved and are not repaired by RW-031.",
    "No metric, curvature, physical geometry, gauge or quantum claim is licensed."
  ],
  "next_frontier": "RW-032 should probe underdetermination by comparing inequivalent finite reversible and nonreversible carriers that satisfy D while preserving all Q-demands, determining exactly where three-token minimality stops.",
  "ledger_line": "RW-031: Q-equal 3-mark/4-edge scalar complexes differ only in hidden 3-token reversible loop actions; ordered commutator returns in commuting case and not in noncommuting case. Listed conservative refinements fail; second token carrier separates. No metric/curvature/quantum claim; necessity OPEN; host receipt pending."
}
```