## RW-040 — The frontier

### 1. Inherited verified state

The inherited ledger through RW-030 is dominated by scalar comparison records, cycle defects, formal faces, and finite-abelian cokernel refinements. The operator caveats remain binding: RW-001..RW-030 were not host-verified, and several late ledger entries depend on undefined numeric data.

The evaluator-assigned state for RW-031..RW-039 supplies the usable frontier:

- RW-031..RW-034 introduced finite token carriers, total state maps, ordered path actions, and face-boundary word residuals separating Q-equal scalar complexes.
- RW-035 and RW-036 found conservative sufficiency for local bijective presentations and for nonnegative duration records; the duration comparison is only a directed quasi-pseudometric.
- RW-037 proved non-identifiability between some internal and geometric-looking order-4 actions under the then-admitted observations.
- RW-038 separated a signed Fourier representation from a nonnegative global measure using CHSH value 82/29 > 2; real matrices realized the same four moments.
- RW-039 assembled a tagged product carrying scalar, duration, token, face, and signed-context components. Its evaluator left open minimality, cross-coordinate interactions, and higher-transition questions, and noted that partial/mixed certificates need support/intersection rules.

The strongest new unresolved obstruction is not another homology refinement. It is the **cross-coordinate** residual explicitly left by RW-039: separate duration and token tags do not determine a joint, state-conditioned duration. This is more immediately witnessable than higher-transition coherence and is not reducible to support intersection by a sentinel argument alone.

### 2. Newly admitted demand

Admit the demand D_COND:

> For a fixed finite word of recorded edges and a specified initial token state, determine the exact accumulated rational duration conditioned on that initial state, while preserving the old edge-global scalar duration and the token transition maps.

This does not silently replace the old duration demand. It adds a joint observation between two coordinates already present separately in RW-039. It does not demand a metric, probability, physical time, or curvature.

### 3. Existing representation

The existing representation q consists of:

- a finite state carrier S;
- total edge maps τ_e : S → S;
- edge-global rational duration weights c(e);
- scalar comparison records;
- face-boundary word residuals;
- signed-context tags;
- the RW-039 tagged product of these components.

For the witness below, face and signed-context tags are trivial and identical. Thus q retains c and τ, but not a state-indexed duration profile.

### 4. Conservative branch A

Branch A attempts to satisfy D_COND using only edge-global scalar weights and total token maps.

For any fixed word w = e_1...e_n, the old accumulated scalar duration is

C_old(w) = Σ_i c(e_i),

which is independent of the initial state. Adding auxiliary states does not change this sum along a fixed word: each edge still contributes its single scalar weight. If one instead lets the edge sequence depend on the state, one has introduced conditional edge selection, which is not the old total-map representation and is not the fixed-word demand.

Therefore Branch A cannot satisfy D_COND on the separating witness below. It fails.

### 5. Exploratory branch B

Branch B adds rational state-indexed cost functions

w_e : S → Q

coupled to the existing total token maps τ_e. For a word e_1...e_n and initial state s_0, define recursively

s_i = τ_{e_i}(s_{i-1}),
C_w(s_0; e_1...e_n) = Σ_i w_{e_i}(s_{i-1}).

The old scalar duration is recovered by the comparison map

π(w)_e = (1/|S|) Σ_{s∈S} w_e(s),

with τ_e unchanged. Constant profiles give an inclusion ι of the old representation into the new one, and π∘ι is the identity on old scalar weights.

Branch B preserves the old scalar comparison records, token path actions, face-boundary residuals, and signed-context tags. It newly satisfies D_COND. It assumes only a finite carrier, rational costs, deterministic total token maps, and a declared averaging normalization. The projection π forgets the state-conditioned profile; the new representation itself retains both the profile and its mean.

### 6. Minimal separating witness

Take S = {0,1}, edges e and f, and token maps

- τ_e = swap(0,1),
- τ_f = identity.

Set old scalar durations c(e) = c(f) = 1. Set scalar comparison records and all face/context tags trivial.

Define two state-indexed profiles:

- System A:
  - w_A(e,0)=0, w_A(e,1)=2;
  - w_A(f,0)=2, w_A(f,1)=0.
- System B:
  - w_B(e,s)=1 and w_B(f,s)=1 for both s∈{0,1}.

Both have mean 1 on each edge and identical token maps, so q(A)=q(B). For the fixed word ef:

- A from state 0: 0 + w_A(f,1) = 0;
- A from state 1: 2 + w_A(f,0) = 4;
- B from state 0: 1+1 = 2;
- B from state 1: 1+1 = 2.

Thus D_COND separates A and B. The old scalar-only computation gives 2 for both systems and both initial states, so it cannot separate them.

### 7. Adversarial review

Begemot generated the two branches and a weighted-automaton alternative. Koroviev attacked necessity: the witness proves that the old representation is insufficient for D_COND, not that state-indexed functions are the only or minimal repair. Polina challenged the framing; the partial-support residual can often be handled by sentinel totalization, whereas the duration-token coupling has a direct finite separator. Annushka supplied the constant-profile control and the A/B pair. Margarita preserved weighted automata and augmented-state alternatives as legitimate underdetermined realizations. Yeshua verified that the mean projection preserves the old scalar demand. The Master formalized the fixed-word independence argument. Jeremy required a finite executable checker. Abadonna refused to promote small enumeration into universal impossibility; the fixed-word independence statement is proved algebraically. Bezdomny recorded the failure of scalar-only separation. Stravinsky interrupted further homology refinement. Pilate checked that Branch A's failure is explicit rather than suppressed. Aphranius noted that the host receipt is still pending. Azazello kept the checker finite. Woland provisionally selects Branch B while leaving necessity and minimality open.

### 8. Exact mathematical claims and hypotheses

Hypotheses: finite state carrier; rational edge-indexed costs; deterministic total token maps; fixed finite word; old scalar duration defined by edge sums; face and signed-context tags trivial in the witness.

- RW040.C-1 [CHECKED]: Systems A and B have identical old scalar duration records, token maps, and trivial auxiliary tags, so q(A)=q(B).
- RW040.C-2 [CHECKED]: For word ef, A has conditioned costs 0 from state 0 and 4 from state 1, while B has 2 from both states.
- RW040.C-3 [PROVED]: In any representation retaining only edge-global scalar weights and fixed-word composition, the accumulated cost of a fixed word is independent of the initial state.
- RW040.C-4 [CHECKED]: The mean projection of both profiles equals the old scalar duration 1 on e and f, and token maps are preserved.
- RW040.C-5 [CHECKED]: The recursive state-indexed cost formula reduces to the old scalar sum for constant profiles.
- RW040.C-6 [OPEN]: Necessity and minimality of state-indexed cost functions are not established; weighted automata or augmented-state encodings may satisfy D_COND.
- RW040.C-7 [PROVED]: No metric, curvature, quantum mechanics, gauge theory, or spacetime structure is derived.
- RW040.C-8 [REFUTED]: The old tagged product with separate scalar duration and token tags suffices to determine state-conditioned path cost.
- RW040.C-9 [CHECKED]: Negative control: scalar-only evaluation gives 2 for both systems and both starts and therefore cannot witness D_COND.

### 9. Lean formalization

No Lean block is supplied. Lean is not executed in this run, and the finite rational witness is fully expressible in the executable checker. Any Lean text would be unexecuted and is therefore omitted rather than mislabeled.

### 10. Executable finite checker

The checker below constructs the two profiles, verifies old-representation equality, computes recursive conditioned costs, checks mean preservation, checks constant-profile reduction, verifies the refutation of old-tag sufficiency, and includes a negative control showing scalar-only evaluation cannot separate the pair.

### 11. Verification receipts

No host receipt is available in this model output. The checker is supplied for host execution; claims marked CHECKED are exactly the finite claims the checker is designed to test, subject to the host's independent receipt. The host receipt remains pending.

### 12. Newly discovered operads

OP-CONDITION: construct a state-indexed cost profile coupled to an existing token carrier, compute conditioned path costs, and verify a declared projection to the old scalar duration. Its open obligations are general finite carriers, multiple edges, partial maps, and minimality.

### 13. Newly discovered antibodies

AB-COORDINATE-COLLAPSE: reject claims that separate tagged coordinates determine their joint or conditional values. Evidence: A and B have identical separate scalar and token tags but different conditioned costs. Open obligation: test higher-order cross-coordinate observations.

### 14. Remaining residuals

- Necessity and minimality of state-indexed costs remain OPEN.
- Equivalence or inequivalence to weighted automata and augmented-state encodings remains OPEN.
- Higher-transition coherence and face-of-face comparisons remain OPEN.
- Partial/mixed certificate support and intersection rules remain only partially treated.
- Joint signed-context × token/duration observations remain OPEN.
- Host execution receipt is pending.

### 15. Next research frontier

Characterize the minimal finite representation needed for joint duration-token observations and compare state-indexed cost functions with weighted automata and augmented-state encodings under explicit comparison maps. Only after that should higher-transition coherence be admitted as a new demand.

```python
# CHECKER
from fractions import Fraction
import sys

states = (0, 1)
edges = ("e", "f")

tau = {
    "e": {0: 1, 1: 0},
    "f": {0: 0, 1: 1},
}

c = {
    "e": Fraction(1),
    "f": Fraction(1),
}

wA = {
    "e": {0: Fraction(0), 1: Fraction(2)},
    "f": {0: Fraction(2), 1: Fraction(0)},
}

wB = {
    "e": {0: Fraction(1), 1: Fraction(1)},
    "f": {0: Fraction(1), 1: Fraction(1)},
}

def mean_weight(w, edge):
    total = Fraction(0)
    for s in states:
        total += w[edge][s]
    return total / len(states)

def project_to_old(w):
    weights = tuple((edge, mean_weight(w, edge)) for edge in edges)
    maps = tuple((edge, tuple(tau[edge][s] for s in states)) for edge in edges)
    return (weights, maps)

def old_representation():
    weights = tuple((edge, c[edge]) for edge in edges)
    maps = tuple((edge, tuple(tau[edge][s] for s in states)) for edge in edges)
    return (weights, maps)

def path_cost(w, start, word):
    s = start
    total = Fraction(0)
    for edge in word:
        total += w[edge][s]
        s = tau[edge][s]
    return total, s

def scalar_only_cost(word):
    total = Fraction(0)
    for edge in word:
        total += c[edge]
    return total

checks = []

def record(claim_id, condition):
    checks.append((claim_id, bool(condition)))

word = ("e", "f")

a0, a0_final = path_cost(wA, 0, word)
a1, a1_final = path_cost(wA, 1, word)
b0, b0_final = path_cost(wB, 0, word)
b1, b1_final = path_cost(wB, 1, word)

old = old_representation()
projA = project_to_old(wA)
projB = project_to_old(wB)

record(
    "RW040.C-1",
    projA == old and projB == old and projA == projB
)

record(
    "RW040.C-2",
    a0 == Fraction(0)
    and a1 == Fraction(4)
    and b0 == Fraction(2)
    and b1 == Fraction(2)
    and a0 != b0
    and a1 != b1
)

record(
    "RW040.C-4",
    all(mean_weight(wA, edge) == c[edge] for edge in edges)
    and all(mean_weight(wB, edge) == c[edge] for edge in edges)
    and all(tau[edge][s] in states for edge in edges for s in states)
)

wConst = {
    "e": {0: c["e"], 1: c["e"]},
    "f": {0: c["f"], 1: c["f"]},
}
const0, _ = path_cost(wConst, 0, word)
const1, _ = path_cost(wConst, 1, word)
old_sum = scalar_only_cost(word)

record(
    "RW040.C-5",
    const0 == old_sum
    and const1 == old_sum
    and old_sum == Fraction(2)
)

record(
    "RW040.C-8",
    projA == projB and (a0, a1) != (b0, b1)
)

scalar_value = scalar_only_cost(word)
record(
    "RW040.C-9",
    scalar_value == Fraction(2)
    and scalar_value == b0
    and scalar_value == b1
    and scalar_value != a0
    and scalar_value != a1
)

all_ok = True
for claim_id, passed in checks:
    if passed:
        print("CHECK " + claim_id + ": PASS")
    else:
        print("CHECK " + claim_id + ": FAIL")
        all_ok = False

if not all_ok:
    sys.exit(1)
```

```json
{
  "walk": "RW-040",
  "demand": "D_COND: for a fixed finite edge word and specified initial token state, determine the exact accumulated rational duration conditioned on that state, while preserving the old edge-global scalar duration and token transition maps.",
  "existing_representation": "Finite state carrier S with total edge maps tau_e:S->S, edge-global rational durations c(e), scalar comparison records, face-boundary word residuals, signed-context tags, and the RW-039 tagged product; face and context tags are trivial in the witness.",
  "branch_A": {
    "summary": "Use only edge-global scalar weights and total token maps from the existing representation.",
    "succeeds": "no",
    "why": "For any fixed word the old accumulated duration is the sum of edge-global weights and is independent of the initial state. Auxiliary states do not alter that fixed-word sum; state-dependent edge selection would already be a new operation."
  },
  "branch_B": {
    "lost_distinction": "The old representation loses the state-conditioned duration profile by retaining only one scalar duration per edge and a separate token map.",
    "separating_witness": {
      "s": "System A with w_A(e,0)=0, w_A(e,1)=2, w_A(f,0)=2, w_A(f,1)=0 and tau_e=swap, tau_f=identity.",
      "t": "System B with w_B(e,s)=1 and w_B(f,s)=1 for both states and the same tau_e=swap, tau_f=identity.",
      "q_equal": "Both systems have mean edge durations c(e)=c(f)=1, identical total token maps, and identical trivial scalar-comparison, face, and signed-context tags.",
      "demand_differs": "For word ef, conditioned duration from state 0 is 0 in A and 2 in B; from state 1 it is 4 in A and 2 in B."
    },
    "structure": "Finite state carrier with total token maps tau_e and rational state-indexed cost functions w_e:S->Q, with recursive path cost C_w(s_0;e_1...e_n)=sum_i w_{e_i}(s_{i-1}) and s_i=tau_{e_i}(s_{i-1}).",
    "comparison_maps": "Projection pi maps w_e to its mean (1/|S|) sum_s w_e(s) while preserving tau_e; inclusion iota maps an old scalar weight to the constant profile. pi composed with iota is the identity on old scalar weights.",
    "preserved_demands": [
      "Old edge-global scalar duration via the mean projection.",
      "Token transition maps and ordered path actions.",
      "Scalar comparison records.",
      "Face-boundary word residuals and signed-context tags, trivially in this witness."
    ],
    "newly_satisfied_demands": [
      "D_COND: exact state-conditioned accumulated rational duration for a fixed word."
    ],
    "assumptions": [
      "Finite state carrier.",
      "Rational state-indexed costs.",
      "Deterministic total token maps.",
      "Declared mean normalization for projection to the old scalar duration."
    ],
    "information_lost": "The projection pi forgets the state-conditioned cost profile; the new representation retains the profile and also recovers the old scalar duration by averaging.",
    "succeeds": "yes"
  },
  "preferred_branch": "B",
  "preferred_reason": "Branch A fails on an explicit finite witness with q(A)=q(B) and different D_COND values. Branch B satisfies the demand and preserves the old scalar and token demands through an explicit projection. Necessity and minimality remain OPEN.",
  "seats_invoked": [
    {"seat": "Begemot", "finding": "Generated the conservative and state-indexed branches plus a weighted-automaton alternative."},
    {"seat": "Koroviev", "finding": "Attacked necessity; the witness proves insufficiency of the old representation, not uniqueness of the repair."},
    {"seat": "Polina", "finding": "Distinguished the cross-coordinate duration-token obstruction from the more easily totalizable support-intersection residual."},
    {"seat": "Annushka", "finding": "Constructed the finite A/B pair and constant-profile control."},
    {"seat": "Margarita", "finding": "Preserved weighted-automaton and augmented-state alternatives as legitimate underdetermined realizations."},
    {"seat": "Yeshua", "finding": "Verified non-destructive preservation of old scalar durations by the mean projection."},
    {"seat": "Master", "finding": "Formalized the fixed-word independence proof for edge-global scalar weights."},
    {"seat": "Jeremy", "finding": "Supplied the finite executable checker."},
    {"seat": "Abadonna", "finding": "Blocked promotion of finite enumeration into universal impossibility."},
    {"seat": "Bezdomny", "finding": "Recorded the explicit failure of scalar-only separation."},
    {"seat": "Stravinsky", "finding": "Interrupted further homology refinement and redirected to the cross-coordinate residual."},
    {"seat": "Pilate", "finding": "Confirmed Branch A's failure is explicit and not suppressed."},
    {"seat": "Aphranius", "finding": "Noted that independent host execution receipt is still pending."},
    {"seat": "Azazello", "finding": "Kept the checker bounded and finite."},
    {"seat": "Woland", "finding": "Provisionally selected Branch B while leaving necessity and minimality open."}
  ],
  "claims": [
    {"id": "RW040.C-1", "status": "CHECKED", "text": "Systems A and B have identical old scalar duration records, token maps, and trivial auxiliary tags, so q(A)=q(B).", "checker_covers": true},
    {"id": "RW040.C-2", "status": "CHECKED", "text": "For word ef, A has conditioned costs 0 from state 0 and 4 from state 1, while B has 2 from both states.", "checker_covers": true},
    {"id": "RW040.C-3", "status": "PROVED", "text": "In any representation retaining only edge-global scalar weights and fixed-word composition, the accumulated cost of a fixed word is independent of the initial state.", "checker_covers": false},
    {"id": "RW040.C-4", "status": "CHECKED", "text": "The mean projection of both profiles equals the old scalar duration 1 on e and f, and token maps are preserved.", "checker_covers": true},
    {"id": "RW040.C-5", "status": "CHECKED", "text": "The recursive state-indexed cost formula reduces to the old scalar sum for constant profiles.", "checker_covers": true},
    {"id": "RW040.C-6", "status": "OPEN", "text": "Necessity and minimality of state-indexed cost functions are not established; weighted automata or augmented-state encodings may satisfy D_COND.", "checker_covers": false},
    {"id": "RW040.C-7", "status": "PROVED", "text": "No metric, curvature, quantum mechanics, gauge theory, or spacetime structure is derived.", "checker_covers": false},
    {"id": "RW040.C-8", "status": "REFUTED", "text": "The old tagged product with separate scalar duration and token tags suffices to determine state-conditioned path cost.", "checker_covers": true},
    {"id": "RW040.C-9", "status": "CHECKED", "text": "Negative control: scalar-only evaluation gives 2 for both systems and both starts and therefore cannot witness D_COND.", "checker_covers": true}
  ],
  "imports_declared": [
    "Finite state carriers and total maps from RW-031..RW-034.",
    "Edge-global rational duration records from RW-036.",
    "Signed-context tag from RW-038, trivial in this witness.",
    "RW-039 tagged-product organization.",
    "Rational arithmetic and finite enumeration supplied by the checker environment."
  ],
  "operads": [
    {"name": "OP-EXPLORE", "scope": "Cross-coordinate duration-token observations.", "evidence": "RW-039 residual and the A/B witness.", "open_obligations": "Higher-transition and signed-context cross-coordinate demands."},
    {"name": "OP-SEPARATE", "scope": "Finite separating witness for D_COND.", "evidence": "A/B conditioned costs 0/4 versus 2/2.", "open_obligations": "Minimal separating carrier and word length."},
    {"name": "OP-COMPARE", "scope": "Compare Branch A and Branch B on identical D_COND.", "evidence": "Branch A fixed-word independence; Branch B recursive cost.", "open_obligations": "Comparison with weighted automata."},
    {"name": "OP-LIFT", "scope": "Add state-indexed rational cost functions.", "evidence": "Mean projection preserves old scalar duration.", "open_obligations": "Necessity and minimality."},
    {"name": "OP-FORGET", "scope": "Determine what the old projection discards.", "evidence": "Mean projection forgets the conditioned profile.", "open_obligations": "Characterize fibers of the projection."},
    {"name": "OP-COUNTERMODEL", "scope": "Alternative realizations and constant-profile control.", "evidence": "Weighted-automaton and augmented-state alternatives remain possible.", "open_obligations": "Construct inequivalent realizations satisfying all observations."},
    {"name": "OP-CONDITION", "scope": "Construct and check state-indexed cost profiles coupled to token maps.", "evidence": "A/B witness and checker claims RW040.C-1, C-2, C-4, C-5.", "open_obligations": "General finite carriers, partial maps, multiple edges, and minimality."}
  ],
  "antibodies": [
    {"name": "AB-COORDINATE-COLLAPSE", "scope": "Reject claims that separate tags determine joint or conditional values.", "evidence": "A and B have identical scalar and token tags but different conditioned costs.", "open_obligations": "Test higher-order cross-coordinate observations."},
    {"name": "AB-NECESSITY", "scope": "Reject necessity claims for state-indexed costs.", "evidence": "Only insufficiency of the old representation is proved.", "open_obligations": "Compare weighted automata and augmented-state encodings."},
    {"name": "AB-FAKE-ESCAPE", "scope": "Require a finite separating witness.", "evidence": "A/B pair with q equality and D_COND difference.", "open_obligations": "None for this witness."},
    {"name": "AB-DEMAND-DRIFT", "scope": "Preserve old scalar and token demands.", "evidence": "Mean projection and unchanged token maps.", "open_obligations": "Check preservation under alternative realizations."},
    {"name": "AB-UNDERDETERMINATION", "scope": "Examine inequivalent realizations.", "evidence": "Weighted-automaton and augmented-state alternatives remain open.", "open_obligations": "Explicit comparison maps among them."}
  ],
  "residuals": [
    "Necessity and minimality of state-indexed costs remain OPEN.",
    "Equivalence or inequivalence to weighted automata and augmented-state encodings remains OPEN.",
    "Higher-transition coherence and face-of-face comparisons remain OPEN.",
    "Partial and mixed certificate support/intersection rules remain only partially treated.",
    "Joint signed-context with token or duration observations remains OPEN.",
    "Host execution receipt is pending."
  ],
  "next_frontier": "Characterize the minimal finite representation for joint duration-token observations and compare state-indexed cost functions with weighted automata and augmented-state encodings under explicit comparison maps; only then admit higher-transition coherence as a new demand.",
  "ledger_line": "RW-040: D_COND conditional duration by token state. Old scalar+token tags identify A/B; path ef costs 0/4 vs 2/2. Branch A fails; state-indexed rational cost profiles preserve mean and token maps. Necessity OPEN; no metric/quantum claim. Checker pending host."
}
```