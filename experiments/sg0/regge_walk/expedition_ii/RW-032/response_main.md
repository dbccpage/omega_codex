## RW-032 — Order-sensitive comparison

### 1. Inherited verified state

I carry forward only the bounded results of RW-031:

- C-RW031-1: the two RW-031 systems have equal static Q data.
- C-RW031-2: under the stipulated sequential reversible token-action semantics, the ordered loop commutator fixes the distinguished token in one system and moves it in the other.
- C-RW031-3 and C-RW031-5: bounded conservative refinements of the listed family failed to separate the systems.
- C-RW031-6: every operation in the explicitly listed inherited family factors through Q.
- C-RW031-7 remains OPEN: neither necessity nor uniqueness of a nonabelian pair or of three-token permutation carriers is established.
- C-RW031-8 records that the token carrier and sequential action semantics were supplied assumptions, not consequences of the older scalar/homological representation.

The older unresolved numerical data c1..c8 and E remain unresolved. No metric, curvature, gauge, geometric, or quantum conclusion is imported.

### 2. Newly admitted demand

Admit, with explicitly stated semantics, the order-sensitive demand D_ord:

> For a finite carrier C with distinguished start state x0, and two total maps A,B:C→C, evaluate the two words AB and BA from x0. Record whether the endpoints differ. The abelianized record retains only the multiset of generators and scalar sums, so AB and BA must have identical abelianized records.

Thus D_ord distinguishes a∘b from b∘a when their abelianized data coincide. The demand does not demand invertibility, identity, or a group. The initial-state evaluation convention is ASSUMED, not derived from Q.

### 3. Existing representation

The inherited static calculus Q stores marks, incidence, directed scalar comparison records, cycle sums, formal-face boundaries, and cellular homology/cokernel data. For the present witness, A and B are represented as two loop records at the same mark, each with scalar value 1. Q retains their multiset but not their traversal order.

RW-031 additionally supplied, under ASSUMED semantics, a reversible three-token carrier. That carrier can distinguish some ordered words, but it is not a consequence of Q alone and it was obtained under the RW-031 reversibility stipulation.

### 4. Conservative branch A

Within Q alone:

- scalar sums satisfy c(A)+c(B)=c(B)+c(A);
- directed cycle boundaries are additive, hence insensitive to the order of two scalar increments;
- reversing an edge orientation is not what swapping AB to BA does; both loop records retain their individual orientations;
- attaching formal faces or appending columns treats the column multiset symmetrically;
- Smith normal form, cokernel, gcd-minor, and modulo-m signatures are unchanged up to permutation of columns.

Hence Q-only refinements in this admitted family do not distinguish AB from BA when the multiset is unchanged. If one first promotes RW-031's assumed three-token reversible action into the inherited structure, then the RW-031 adjacent-transposition pair already distinguishes order; that is a conditional reuse of a supplied action semantics, not a derivation from Q. Under the strict licensed Q calculus, branch A fails.

### 5. Exploratory branch B

**Distinction lost by Q.** Q forgets the ordered application of two local comparison actions; it retains only their multiset and scalar invariants.

**Proposed structure.** A finite carrier C, a distinguished start state x0, and total self-maps A,B:C→C with evaluation by composition. No inverse, identity requirement, or predetermined group is assumed. Equivalently, one admits an ordered action of two-letter words on a finite state carrier.

Two inequivalent realizations are retained:

1. **Noninvertible two-state realization.** C={0,1}, A=constant 0, B=swap. Starting at 0, applying A then B gives 1, while applying B then A gives 0. A is not invertible.
2. **Reversible three-state realization.** C={0,1,2}, A=transposition of 0 and 1, B=transposition of 1 and 2. Starting at 0, A then B gives 2, while B then A gives 1. This is the reusable RW-031 kind of witness.

**Comparison maps.** Both realizations map to the same Q signature: one origin, generator multiset {A,B}, sum of scalar values 2, and no formal face. The two-state realization imposes no reversibility; the three-state realization preserves the RW-031 reversibility demand. The inclusion of irreversible processes into the two-state carrier is itself tracked as an information obligation, not hidden.

**Preserved demands.** All static Q coincidences, scalar sums, cycle boundaries, and the RW-031 demands when reversibility is explicitly imposed are preserved in the corresponding reversible realization.

**Newly satisfied demand.** D_ord is satisfied by both realizations.

**Assumptions introduced.** Finite carrier existence, distinguished start state, total-map semantics, and ordered evaluation.

**Information lost.** The two-state carrier discards reversibility and therefore cannot serve a demand requiring invertible comparisons. Conversely, the three-state carrier has one more state than needed when reversibility is not demanded. Neither realization by itself establishes necessity under every possible encoding.

### 6. Minimal separating witness

The smallest total-map witness on a finite carrier has two states. On zero or one state there is only one self-map, so no two maps can fail to commute. On two states, A=(0,0) and B=(1,0) give

- apply A then B from 0: 1;
- apply B then A from 0: 0.

The two sequences have the same generator multiset {A,B}; their abelianized counts are both (1,1).

If reversibility is required, the smallest carrier has three states. On one or two states all permutations commute; on three states A=(0 1), B=(1 2) give distinct endpoints 2 and 1 from start 0, again with equal counts and equal parity.

Thus two states suffice without reversibility, while three states are necessary and sufficient under reversibility. This is not a universal necessity claim about every possible representation.

### 7. Adversarial review

- **Koroviev:** Q linearity establishes only order-invariance in the declared scalar/homological family, not impossibility of arbitrary encodings.
- **Annushka:** The one-state and two-state exhaustion is small enough to prove directly; the two-state constant/swap pair is an explicit minimal counterexample to group necessity.
- **Margarita:** Reversible and nonreversible realizations are inequivalent and must both be kept; neither is silently optimized away.
- **Abadonna:** The n=2 and n=3 statements are exact finite calculations. The modulo/gcd sweep is only a bounded check and is not promoted into universal impossibility.
- **Pilate:** A claim that order sensitivity “requires a noncommutative group” is premature and is refuted by the noninvertible two-state witness.
- **Bezdomny:** RW-031's three-token carrier already exhibits ordered noncommutation; calling the raw capability entirely new would violate AB-NOVELTY. What is new is the smaller noninvertible boundary and the precise reversible/nonreversible separation.
- **Jeremy:** A finite checker with exhaustive one- and two-state total-map checks and reversible two-state checks is supplied; the host alone issues its receipt.
- **Woland:** No seat certifies its own construction. Branch B is recorded as successful under the declared assumptions, with necessity OPEN.

### 8. Claims and classifications

- **C-RW032-1 — PROVED.** The two ordered sequence records AB and BA have equal declared Q signatures: same origin, sorted generator multiset, scalar sum, and empty formal-face boundary.
- **C-RW032-2 — PROVED.** On the two-state carrier with A=constant 0 and B=swap, starting at 0, A then B ends at 1 and B then A ends at 0.
- **C-RW032-3 — PROVED.** No zero- or one-state pair of total self-maps fails to commute; the explicit two-state pair establishes two states as the minimum for total-map order sensitivity.
- **C-RW032-4 — PROVED.** Among reversible carriers, all permutations on zero, one, or two states commute in pairs; three adjacent transpositions give a two-state-independent order witness, so three states are the reversible minimum.
- **C-RW032-5 — REFUTED.** Order-sensitive comparison does not require a nonabelian group or invertible generators; the two-state constant/swap witness contains a noninvertible map.
- **C-RW032-6 — PROVED.** Every invariant of Q formed from scalar sums, cycle boundaries, and cokernel/Smith data of an unordered column multiset is unchanged by interchanging two loop-order increments with the same multiset; this follows algebraically, not by enumeration.
- **C-RW032-7 — PROVED.** For explicit scalar values in [-4,4] and moduli 2 through 12, sum residues and elementary gcd-minor signatures are equal under swapping the two appended columns. This is only a bounded test.
- **C-RW032-8 — OPEN.** Whether every representation sufficient for D_ord must contain an ordered finite-state action or an equivalent non-compositional lookup structure remains undetermined.
- **C-RW032-9 — ASSUMED.** The distinguished initial state, total self-map evaluation semantics, and choice of Q signature are supplied definitions, not derived from earlier walks.
- **C-RW032-10 — REFUTED.** The negative-control assertion that a noncommuting pair of total maps exists on a one-point carrier is false.

### 9. Lean formalization

No Lean file was executed in this run. The finite witnesses and minimal small-cardinality exclusions are supplied through the executable checker instead; no Lean claim is labeled CHECKED.

### 10. Executable finite checker

The checker below:

- tests Q-signature equality;
- tests the two-state noninvertible witness;
- exhausts all total maps on zero and one state and all maps on two states for the minimality claim;
- exhausts reversible permutations on zero, one, and two states and constructs the three-state witness;
- checks noninvertibility of the two-state constant map;
- checks the bounded scalar/modulus/gcd sweep;
- contains a negative control on one-point noncommuting maps;
- exits nonzero if any check fails.

### 11. Verification receipts

No host execution receipt is available in this generation call. The checker is executable and is the sole candidate receipt mechanism; the host must run it. Accordingly, this walk does not self-certify any new claim as CHECKED.

### 12. Operads

Used OP-SEPARATE, OP-COMPARE, OP-EXHAUST, OP-COUNTERMODEL, and OP-FORGET. No new operad is claimed. The bounded exhaustion covers specified small state cardinalities and scalar ranges only.

### 13. Antibodies

AB-FAKE-ESCAPE was applied: the separating pair is explicit. AB-NECESSITY was applied: necessity beyond the finite carrier model stays OPEN. AB-NOVELTY was applied by retaining the RW-031 reversible rationalization. AB-UNDERDETERMINATION is enforced by keeping both reversible and nonreversible carriers. AB-DEMAND-DRIFT is controlled by comparing words with identical generator multisets and identical Q signatures.

### 14. Remaining residuals

- The host receipt is pending.
- Necessity of a finite-state action representation under all conceivable encodings remains OPEN.
- The two-state realization discards reversibility; the three-state realization is not minimal if reversibility is dropped.
- The modulo/gcd sweep does not establish universal conservative impossibility; C-RW032-6 supplies the algebraic reason only within the declared Q family.
- RW-031 C-RW031-7 remains OPEN.
- c1..c8 and E remain unresolved.

### 15. Next research frontier

RW-033 should test whether a global two-entry ordered lookup can distinguish the two words without any composition carrier, and formulate a finite criterion separating “ordered table” from “state-dependent composition.” It should also test whether longer words or a reversibility-preserving demand can distinguish the two-state noninvertible carrier from a reversible carrier without silently changing D_ord.

```python
# CHECKER
import sys
import itertools
import math

results = []

def emit(cid, ok):
    value = bool(ok)
    print("CHECK " + cid + ": " + ("PASS" if value else "FAIL"))
    results.append(value)

def compose(f, g):
    # f after g
    return tuple(f[g[i]] for i in range(len(g)))

def commutes(f, g):
    return compose(f, g) == compose(g, f)

def all_total_maps(n):
    return list(itertools.product(range(n), repeat=n))

def all_perms(n):
    return [tuple(p) for p in itertools.permutations(range(n))]

def q_signature(start, generators, scalar_values):
    return (
        start,
        tuple(sorted(generators)),
        sum(scalar_values),
        ()
    )

# C-RW032-1: equal declared Q signatures for AB and BA
sig_ab = q_signature(0, ["A", "B"], [1, 1])
sig_ba = q_signature(0, ["B", "A"], [1, 1])
emit("C-RW032-1", sig_ab == sig_ba)

# C-RW032-2: two-state noninvertible witness
A2 = (0, 0)       # constant 0
B2 = (1, 0)       # swap 0 and 1
end_ab = compose(B2, A2)[0]   # apply A then B
end_ba = compose(A2, B2)[0]   # apply B then A
emit("C-RW032-2",
     (A2 != B2) and (not commutes(A2, B2)) and (end_ab == 1) and (end_ba == 0))

# C-RW032-3: minimal total-map carrier size is 2
exists_bad_0_or_1 = False
for n in (0, 1):
    maps = all_total_maps(n)
    for f, g in itertools.product(maps, repeat=2):
        if not commutes(f, g):
            exists_bad_0_or_1 = True

maps2 = all_total_maps(2)
exists_bad_2 = any(not commutes(f, g)
                   for f, g in itertools.product(maps2, repeat=2))
emit("C-RW032-3", (not exists_bad_0_or_1) and exists_bad_2)

# C-RW032-4: reversible minimum is 3
rev_bad_below_3 = False
for n in (0, 1, 2):
    perms = all_perms(n)
    for f, g in itertools.product(perms, repeat=2):
        if not commutes(f, g):
            rev_bad_below_3 = True

A3 = (1, 0, 2)   # swap 0 and 1
B3 = (0, 2, 1)   # swap 1 and 2
rev_end_ab = compose(B3, A3)[0]
rev_end_ba = compose(A3, B3)[0]
rev_sig_ab = q_signature(0, ["A", "B"], [1, 1])
rev_sig_ba = q_signature(0, ["B", "A"], [1, 1])
emit("C-RW032-4",
     (not rev_bad_below_3) and
     (not commutes(A3, B3)) and
     (rev_end_ab == 2) and
     (rev_end_ba == 1) and
     (rev_sig_ab == rev_sig_ba))

# C-RW032-5: refutes necessity of group/invertible maps
noninvertible_A2 = len(set(A2)) < len(A2)
emit("C-RW032-5",
     noninvertible_A2 and (not commutes(A2, B2)))

# C-RW032-7: bounded scalar residue and elementary gcd-minor sweep
def gcd_list(values):
    g = 0
    for v in values:
        g = math.gcd(g, abs(v))
    return g

sweep_ok = True
for m in range(2, 13):
    for va in range(-4, 5):
        for vb in range(-4, 5):
            if (va + vb) % m != (vb + va) % m:
                sweep_ok = False
            if gcd_list([m, va, vb]) != gcd_list([m, vb, va]):
                sweep_ok = False
            if tuple(sorted([m, va, vb])) != tuple(sorted([m, vb, va])):
                sweep_ok = False
emit("C-RW032-7", sweep_ok)

# C-RW032-10: negative control.
# A noncommuting pair on a one-point carrier must not exist.
maps1 = all_total_maps(1)
exists_bad_1 = any(not commutes(f, g)
                   for f, g in itertools.product(maps1, repeat=2))
emit("C-RW032-10", not exists_bad_1)

if not all(results):
    sys.exit(1)
sys.exit(0)
```

```json
{
  "walk": "RW-032",
  "demand": "D_ord: distinguish the ordered words AB and BA from a distinguished start state on a finite carrier, while retaining identical abelianized data (same generator multiset and scalar sums); reversibility is not built into the demand.",
  "existing_representation": "Static Q calculus: marks, directed scalar comparisons, cycle sums, formal-face boundaries, and cellular/cokernel data, with no ordered action semantics. RW-031 also supplied, under ASSUMED semantics, a reversible three-token action carrier whose necessity remains OPEN.",
  "branch_A": {
    "summary": "Attempt to distinguish AB from BA using Q scalar sums, cycle boundaries, formal faces, appended columns, SNF/cokernel data, and modulo reductions.",
    "succeeds": "no",
    "why": "All listed operations are additive or symmetric in the column multiset, so swapping traversal order leaves them unchanged for two loop records with identical scalar multiset. If RW-031's assumed three-token carrier is promoted first, that carrier can distinguish order, but that is reuse of supplied action semantics rather than a Q-only conservative derivation."
  },
  "branch_B": {
    "lost_distinction": "Q forgets the ordered application of two local comparison actions and retains only their multiset, scalar sums, and incidence columns.",
    "separating_witness": {
      "s": "On carrier {0,1}, A=constant 0 and B=swap, apply A then B from 0; endpoint is 1.",
      "t": "On the same carrier and from the same start 0, apply B then A; endpoint is 0.",
      "q_equal": "Both records have origin 0, sorted generator multiset {A,B}, scalar sum 2, and no formal-face boundary.",
      "demand_differs": "D_ord endpoint is 1 for s and 0 for t, although their declared Q/abelianized signatures are equal."
    },
    "structure": "A finite carrier with distinguished start state and two total self-maps evaluated by ordered composition. Identity and inverses are not required. Two realizations are retained: a noninvertible two-state carrier and a reversible three-state permutation carrier.",
    "comparison_maps": "Both realizations induce the same declared Q signature (one origin, generator multiset {A,B}, scalar sum 2, no face). The reversible realization additionally preserves the RW-031 reversibility condition; the two-state realization does not.",
    "preserved_demands": [
      "All static Q scalar multiset, cycle-sum, and face-boundary coincidences for the declared witness",
      "The RW-031 reversible action witness when the explicit reversibility restriction is imposed"
    ],
    "newly_satisfied_demands": [
      "D_ord distinguishes the endpoints of the two ordered words with identical abelianized data"
    ],
    "assumptions": [
      "Existence of a finite carrier and a distinguished start state",
      "Total self-map semantics for A and B",
      "Sequential application order is observable",
      "Q is scored on the declared abelianized/static signature"
    ],
    "information_lost": "The two-state realization discards reversibility; the three-state realization uses an extra state when reversibility is not required. Neither realization establishes necessity for arbitrary alternative encodings.",
    "succeeds": "yes"
  },
  "preferred_branch": "B",
  "preferred_reason": "Strict Q-only branch A fails while branch B gives an explicit finite separating witness. The reversible three-state realization is not structurally novel relative to RW-031 and is retained; the new finding is that an irreversible two-state realization is smaller. No universal necessity claim is made.",
  "seats_invoked": [
    {
      "seat": "Begemot",
      "finding": "Generated both the noninvertible two-state realization and the reversible three-state realization."
    },
    {
      "seat": "Annushka",
      "finding": "Produced the constant/swap two-state counterexample and checked the zero/one-state exclusions."
    },
    {
      "seat": "Margarita",
      "finding": "Preserved reversible and nonreversible alternatives as inequivalent realizations rather than collapsing them."
    },
    {
      "seat": "Koroviev",
      "finding": "Restricted branch A failure to the declared Q operation family and refused a universal impossibility claim."
    },
    {
      "seat": "Pilate",
      "finding": "Flagged any claim that a nonabelian group is necessary; the two-state noninvertible witness refutes it."
    },
    {
      "seat": "Bezdomny",
      "finding": "Recorded that RW-031 already supplied an ordered reversible witness, preventing a false novelty claim."
    },
    {
      "seat": "Abadonna",
      "finding": "Separated exact small-cardinality arguments from the bounded scalar residue sweep."
    },
    {
      "seat": "Jeremy",
      "finding": "Required and supplied an executable finite checker with exhaustive small-domain tests and a negative control."
    },
    {
      "seat": "Woland",
      "finding": "Selected branch B subject to declared assumptions, left necessity OPEN, and deferred certification to the host."
    }
  ],
  "claims": [
    {
      "id": "C-RW032-1",
      "status": "PROVED",
      "text": "The two ordered sequence records AB and BA have equal declared Q signatures: same origin, sorted generator multiset, scalar sum, and empty formal-face boundary.",
      "checker_covers": true
    },
    {
      "id": "C-RW032-2",
      "status": "PROVED",
      "text": "On the two-state carrier with A=constant 0 and B=swap, starting at 0, A then B ends at 1 and B then A ends at 0.",
      "checker_covers": true
    },
    {
      "id": "C-RW032-3",
      "status": "PROVED",
      "text": "No zero- or one-state pair of total self-maps fails to commute; the explicit two-state pair establishes two states as the minimum for total-map order sensitivity.",
      "checker_covers": true
    },
    {
      "id": "C-RW032-4",
      "status": "PROVED",
      "text": "Among reversible carriers, all permutations on zero, one, or two states commute in pairs; three adjacent transpositions give an order witness, so three states are the reversible minimum.",
      "checker_covers": true
    },
    {
      "id": "C-RW032-5",
      "status": "REFUTED",
      "text": "Order-sensitive comparison requires a nonabelian group structure with invertible generators.",
      "checker_covers": true
    },
    {
      "id": "C-RW032-6",
      "status": "PROVED",
      "text": "Every invariant of Q formed from scalar sums, cycle boundaries, and cokernel or Smith data of an unordered column multiset is unchanged by interchanging two loop-order increments with the same multiset; this follows algebraically rather than by finite enumeration.",
      "checker_covers": false
    },
    {
      "id": "C-RW032-7",
      "status": "PROVED",
      "text": "For scalar values in [-4,4] and moduli 2 through 12, sum residues and elementary gcd-minor signatures are equal under swapping the two appended columns; this is only a bounded test.",
      "checker_covers": true
    },
    {
      "id": "C-RW032-8",
      "status": "OPEN",
      "text": "Whether every representation sufficient for D_ord must contain an ordered finite-state action or an equivalent non-compositional lookup structure remains undetermined.",
      "checker_covers": false
    },
    {
      "id": "C-RW032-9",
      "status": "ASSUMED",
      "text": "The distinguished initial state, total self-map evaluation semantics, and choice of Q signature are supplied definitions, not derived from earlier walks.",
      "checker_covers": false
    },
    {
      "id": "C-RW032-10",
      "status": "REFUTED",
      "text": "A noncommuting pair of total maps exists on a one-point carrier.",
      "checker_covers": true
    }
  ],
  "imports_declared": [
    "Finite carrier and distinguished start state",
    "Total self-map composition semantics",
    "Ordered word evaluation",
    "Abelianized multiset abstraction for Q",
    "RW-031 reversible token-action carrier as an ASSUMED reusable realization",
    "Reversibility restriction used only to compare minimality"
  ],
  "operads": [
    {
      "name": "OP-SEPARATE",
      "scope": "Construct a finite pair with equal Q signatures and different ordered endpoints.",
      "evidence": "Constant-0 plus swap on two states gives endpoints 1 and 0 from start 0.",
      "open_obligations": "Separate against arbitrary encodings beyond the declared Q calculus."
    },
    {
      "name": "OP-COMPARE",
      "scope": "Compare conservative Q refinements against state-action representations under D_ord.",
      "evidence": "Scalar/homological operations preserve multiset symmetry; the two-state and three-state actions separate order.",
      "open_obligations": "Compare non-compositional global lookup encodings in a future walk."
    },
    {
      "name": "OP-EXHAUST",
      "scope": "Bounded domains: total maps on 0 and 1 states for exclusion, all maps on 2 states for existence, permutations on 0,1,2 for reversible exclusion, scalars [-4,4], moduli 2..12.",
      "evidence": "Explicit finite enumeration and direct small-domain proofs.",
      "open_obligations": "Do not promote these bounded results beyond the stated domains."
    },
    {
      "name": "OP-COUNTERMODEL",
      "scope": "Countermodel to necessity of a group or invertible generators.",
      "evidence": "Constant map on two states is noninvertible and does not commute with swap.",
      "open_obligations": "Necessity under arbitrary representations remains OPEN."
    },
    {
      "name": "OP-FORGET",
      "scope": "Identify information discarded by Q and by each carrier choice.",
      "evidence": "Q forgets traversal order; the two-state carrier forgets reversibility; the three-state carrier adds an unnecessary state absent reversibility.",
      "open_obligations": "Formalize a general forgetting/comparison criterion for lookup versus action models."
    }
  ],
  "antibodies": [
    {
      "name": "AB-FAKE-ESCAPE",
      "scope": "Require a finite Q-equal separating witness for any claimed escape.",
      "evidence": "The constant-0/swap witness has explicit equal Q signatures and unequal endpoints.",
      "open_obligations": "None for this bounded witness."
    },
    {
      "name": "AB-NECESSITY",
      "scope": "Prevent promoting success of the two-state carrier into universal necessity.",
      "evidence": "Claim C-RW032-8 is retained OPEN.",
      "open_obligations": "Investigate lookup and other non-compositional encodings."
    },
    {
      "name": "AB-NOVELTY",
      "scope": "Reject false novelty when RW-031 already supplies an equivalent ordered reversible witness.",
      "evidence": "Three-token adjacent transpositions are explicitly retained as the reusable RW-031-type realization.",
      "open_obligations": "Only the noninvertible two-state minimality is recorded as new."
    },
    {
      "name": "AB-UNDERDETERMINATION",
      "scope": "Retain inequivalent reversible and nonreversible realizations satisfying the same Q observations.",
      "evidence": "Both realizations are compared without declaring one universally preferable.",
      "open_obligations": "A future admitted demand could separate them."
    },
    {
      "name": "AB-DEMAND-DRIFT",
      "scope": "Ensure the compared sequences have the same generator multiset and scalar data.",
      "evidence": "AB and BA both have one A, one B, scalar sum 2, and empty face boundary.",
      "open_obligations": "Track any future lengthening or added reversibility demand explicitly."
    },
    {
      "name": "AB-IMPORT",
      "scope": "Declare composition, start-state, and total-map assumptions rather than presenting them as derived from Q.",
      "evidence": "C-RW032-9 is ASSUMED and listed in imports_declared.",
      "open_obligations": "None beyond preserving provenance."
    }
  ],
  "residuals": [
    "No host execution receipt exists yet; this walk does not self-certify any new claim as CHECKED.",
    "C-RW032-8 remains OPEN: necessity of a finite-state ordered action under arbitrary possible representations is not established.",
    "The two-state witness is not reversible; the three-state witness is not minimal without a reversibility demand.",
    "The scalar residue and gcd sweep is bounded and is not a universal impossibility result; C-RW032-6 supplies only the algebraic Q-family argument.",
    "RW-031 C-RW031-7 on necessity and uniqueness of nonabelian/reversible carriers remains OPEN.",
    "Inherited c1..c8 and E remain unresolved.",
    "No metric, curvature, geometry, gauge, or quantum interpretation is licensed."
  ],
  "next_frontier": "RW-033 should compare a global ordered lookup table on a finite set against a state-dependent composition carrier, formulate a finite criterion that distinguishes them without silently assuming an action representation, and test longer words or added reversibility as separating demands.",
  "ledger_line": "RW-032: D_ord compares AB and BA with equal multiset Q data. Static Q cannot separate. Two-mark constant-0 and swap maps give 1 vs 0; reversible minimum is 3 marks; invertible group not needed. RW-031 3-token witness reusable. Necessity OPEN; host receipt pending."
}
```