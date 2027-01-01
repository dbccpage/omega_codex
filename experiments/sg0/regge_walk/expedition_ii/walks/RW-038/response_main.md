## RW-038 — Incompatible demands and a finite CHSH-style obstruction

### 1. Inherited verified state

From the carried expedition state, I use only the following boundaries. RW-031 and RW-032 separated scalar Q-equality from finite state-action order. RW-033 separated zero scalar edge records from identity versus swap transport. RW-034 introduced boundary-wordization modulo basepoint conjugacy and showed nonzero loop holonomy without curvature. RW-035 proved that local bijective re-presentation preserves image/cardinality and conjugacy data and gives finite decidability. RW-036 showed that Q computes path sums and directed route minima, without forcing symmetry or a metric. RW-037 found no admitted demand separating geometric from internal transport and warned that storage/factor tags are not new capacity.

No U(1), SU(2), SU(3), geometry, curvature, gauge theory, quantum mechanics, or Hilbert-space semantics are inherited or imported as established. The unresolved historical data c1..c8 and E are not used.

### 2. Newly admitted demand

Let four binary marks be denoted A0, A1, B0, B1, taking values in {+1,-1}. Admit the local pair-record table

- c(A0,B0) = 20/29,
- c(A0,B1) = 20/29,
- c(A1,B0) = 21/29,
- c(A1,B1) = -21/29.

The new demand D_PAIRJOINT is: exhibit one carrier containing all four marks, reuse each mark in both contexts in which it occurs, and realize all four pair records simultaneously by the chosen pair-evaluation semantics. The semantics is deliberately not fixed to nonnegative probability, signed weight, matrix product, or context-local data; those are competing candidates.

Each individual pair record is realizable as a nonnegative binary distribution because each number lies in [-1,1]: put mass (1+c)/2 on product +1 and (1-c)/2 on product -1. Thus four individually realizable demands are present.

### 3. Existing representation

The existing representation Q consists of finite local scalar comparison records, cycle defects, durations, and finite state maps with ordered path action. Q can store the four numbers and can compute their CHSH-style expression. Q does not supply an operation that mixes global binary assignments with signed real coefficients, nor does it supply context-dependent noncommuting operators. Storing the four records is not the same as satisfying D_PAIRJOINT.

### 4. Conservative branch A

Branch A attempts to satisfy D_PAIRJOINT using the existing scalar and finite-map apparatus.

A context-indexed listing gives a separate local distribution for each of the four pairs; this retains the local records but rejects reuse of a single shared carrier, so it fails D_PAIRJOINT rather than satisfying it.

A deterministic assignment a0,a1,b0,b1 in {+1,-1} gives the quantity

a0*b0 + a0*b1 + a1*b0 - a1*b1
 = a0(b0+b1) + a1(b0-b1).

For every Boolean assignment, one of b0+b1 and b0-b1 is ±2 and the other is 0, so the value lies in {-2,+2}. Hence every deterministic assignment, and therefore every nonnegative mixture or integer-multiplicity ensemble of deterministic assignments, satisfies the CHSH bound ≤ 2.

The record table requires

20/29 + 20/29 + 21/29 - (-21/29) = 82/29 > 2.

Therefore no deterministic finite-map realization and no nonnegative weighted realization can satisfy D_PAIRJOINT. Branch A fails on the admitted demand.

### 5. Exploratory branch B

Branch B adds representational capacity rather than refining scalar labels.

**Signed-measure candidate.** On the sixteen assignments (a0,a1,b0,b1) in {±1}^4, define

w(a0,a1,b0,b1) =
 (1/16)[1 + c00*a0*b0 + c01*a0*b1 + c10*a1*b0 + c11*a1*b1].

Characters of the Boolean sign group are orthogonal, so sum w = 1 and the four pair moments are exactly c00, c01, c10, c11. Some weights are negative: for example with a0=-1, b0=b1=1, any a1, the bracket is 1 - 40/29 = -11/29. Thus w is a normalized real signed measure, not a probability measure.

This candidate preserves all four pair records and introduces one assumption: negative real weights are permitted. It discards interpretation as an ordinary nonnegative probability distribution.

**Noncommutative matrix and projection candidate.** In real two-dimensional matrix algebra, take

A0 = [[1,0],[0,-1]], A1 = [[0,1],[1,0]],
B0 = (1/29)[[20,21],[21,-20]],
B1 = (1/29)[[20,-21],[-21,-20]],

state vector e0 = (1,0)^T, and evaluate pair records by the real bilinear form e0^T A_i B_j e0. Direct calculation gives exactly 20/29, 20/29, 21/29, -21/29. All four matrices are symmetric involutions.

The +1 effects P_O = (I+O)/2 are rank-one symmetric projections. They are idempotent and reuse the same operator in both contexts, but A1 and B0 do not commute; applying A1 then B0 and applying B0 then A1 to e0 produces distinct vectors. Moreover (I-P_A1)(I? no: (I-P_A1)) applied after Q_B0 to e0 has nonzero squared norm, so a genuine projection residual exists. This is finite matrix algebra, not a Hilbert-space or quantum-mechanical interpretation. It discards a single simultaneous Boolean valuation and replaces it with context-dependent ordered products.

**Complex amplitudes.** For the present real pair tables, any normalized complex weight w = u + iv whose pair equations have real coefficients splits into real equations for u and v. Its real part u already satisfies the equations. Thus complex scalar weights do not separate this table from signed real weights. If instead one imposes nonnegative squared-modulus Born weights over global assignments, the CHSH bound 2 again excludes the table. A complex wavefunction adds nothing over the displayed real two-dimensional realization here.

**Projection residual.** The displayed matrix model already has an exact idempotent-projection realization. Projection residuals do not give a separate advantage on this table beyond a subclass of the real matrix candidate. If an added demand requires local idempotent positive effects P²=P, projections satisfy it while bare signed weights do not.

**Classical contextuality.** Context-local realizations reproduce each pair record but fail shared-mark reuse. They represent the incompatibility as context dependence, not as one global carrier. Therefore they fail D_PAIRJOINT but succeed at merely recording the obstruction.

**Other existing structure.** Three-state total permutations already produce order-sensitive composition, as inherited from RW-032; matrices are not required for ordering alone. A product of signed weights on one component and inherited permutations on another can meet disjoint correlation and order observations. Consequently no necessity argument for matrices or projections is currently licensed.

Comparison maps preserve the four pair evaluations. Information lost by the signed candidate is positivity; information lost by the matrix candidate is a single simultaneous ±1-valued assignment. The matrix and signed candidates are inequivalent under the currently admitted comparisons, so neither may be declared uniquely correct.

### 6. Separating witness

For the current scalar representation Q, take two finite objects with the same four scalar pair records:

- s: the four context-wise pairs with no shared carrier realization;
- t: the same four pairs together with the 16-entry signed weight w above.

Both have the same Q image: the four numbers 20/29, 20/29, 21/29, -21/29. Yet D_PAIRJOINT fails for s and holds for t. This is the finite separating witness. Within the declared four-pair CHSH family, the four entries are sufficient to force the classical bound violation; I do not claim global minimality over all possible demands.

The demands separating competitors are:

- D_PAIRJOINT with shared marks separates context-indexed data from signed or matrix carriers.
- D_NONNEG separates probability/nonnegative mass from signed weights and nonnegative vector-state matrix realizations.
- D_ORDER separates commuting scalar signed or complex weights from noncommuting matrices, but does not separate matrices from already inherited finite permutations.
- D_IDEMPOTENT_EFFECT separates projection realizations from bare signed weights.
- D_POSITIVE_GLOBAL_BORN separates global squared-modulus scalar amplitudes from context-dependent noncommuting operators only when operator semantics is allowed; under global Born weights the CHSH bound still excludes the table.
- No currently admitted demand favors complex scalar amplitudes over real signed or real matrix realizations.

### 7. Adversarial review

Koroviev attacks the claim that the CHSH violation is quantum: it is only a finite inequality, and a signed real measure already succeeds. Polina notes that the word "joint" was doing hidden work until shared-mark reuse was stated explicitly. Annushka supplies the negative assignment giving weight -11/464 and the two-state individual realizations. Margarita preserves signed and matrix alternatives as inequivalent.

Pilate checks for demand drift: matrix products are not silently identified with probability assignments. They satisfy the same observation-level pair-evaluation demand with a different admitted semantics, and that semantic difference is recorded. Begemot notes that complex amplitudes would be novelty without capacity if allowed to inherit a real solution. Abadonna rejects identifying a projection residual with physical curvature or quantum measurement.

Stravinsky finds no need to repeat integral homology: the table already has a finite CHSH witness and the old refinement basin would only restate the four numbers. Jeremy requires exact rational checks, supplied below. Aphranius notes that no independent host receipt exists in this reply; the submitted checker awaits host execution. Woland routes toward signed/structural exploration for D_PAIRJOINT, while recording that the host evaluator, not this narrative, decides validity.

### 8. Exact claims and hypotheses

- **RW-038.C-1 [CHECKED]** Each of the four individual pair records is realizable by a nonnegative binary distribution.
- **RW-038.C-2 [PROVED]** Every deterministic Boolean assignment, and every nonnegative mixture of such assignments, has CHSH expression at most 2; 82/29 > 2.
- **RW-038.C-3 [PROVED]** No single nonnegative probability distribution on four ±1 marks realizes all four pair records simultaneously.
- **RW-038.C-4 [CHECKED]** The displayed real signed weight w sums to 1, has negative entries, and has the four required pair moments.
- **RW-038.C-5 [CHECKED]** The four displayed rational real symmetric matrices and state e0 realize the same pair records.
- **RW-038.C-6 [CHECKED]** The matrix realization has nonzero A1-B0 commutator, distinct ordered applications to e0, and a nonzero projection residual; its rank-one plus effects are idempotent.
- **RW-038.C-7 [PROVED]** Complex scalar weights add no capacity for the present real linear pair equations; their real parts already solve them, while global nonnegative squared-modulus interpretations are excluded by C-3.
- **RW-038.C-8 [REFUTED]** This obstruction forces complex amplitudes, Hilbert space, or a quantum-mechanical interpretation.
- **RW-038.C-9 [CHECKED]** Order sensitivity is already realized by total permutations on three states, so noncommutative matrices are not necessary for order alone.
- **RW-038.C-10 [OPEN]** Whether any future coupled demand makes the matrix/projector representation necessary or minimal.
- **RW-038.C-11 [ASSUMED]** Cross-candidate comparison uses the common real-valued pair-evaluation observation; no physical probability, quantum measurement, metric, or curvature meaning is assumed.

### 9. Lean formalization where appropriate

Lean is not executed in this run. The Lean block below is illustrative and explicitly UNEXECUTED; it cannot support any CHECKED status.

### 10. Executable finite checker

The single Python checker below verifies the rational table, individual realizability, Boolean CHSH bound, signed measure, matrix and projection realization, noncommutativity/order, permutation order witness, and a negative control. It awaits host execution.

### 11. Actual verification receipts

No host or independent verification receipt is available inside this reply. All finite assertions marked CHECKED are submitted to the host checker and remain pending that receipt. No Lean file is claimed executed. No self-certification is claimed.

### 12. Newly discovered operads

None newly named. OP-SEPARATE, OP-COMPARE, OP-EXHAUST, OP-LIFT, OP-FORGET, and OP-COUNTERMODEL are applied to the bounded 16-assignment and 2x2 arithmetic domains. Bounded exhaustion is not universal impossibility.

### 13. Newly discovered antibodies

None newly named. Existing antibodies AB-NECESSITY, AB-IMPORT, AB-NOVELTY, AB-DEMAND-DRIFT, AB-UNDERDETERMINATION, and AB-BASIN are triggered and recorded below.

### 14. Remaining residuals

- No necessity or minimality theorem for signed weights, matrices, or projections.
- Whether a single-carrier demand combining CHSH evaluation with order-sensitive sequential action separates matrices from signed-plus-permutation products.
- No exact physical semantics for matrix expectation, projection residual, or signed negativity.
- No theorem deciding when complex amplitudes are required; an imaginary-valued observable/order demand has not been admitted.
- No universal exhaustion beyond the declared finite tests.

### 15. Next research frontier

RW-039 should test a *coupled* demand requiring the same four entities to supply both CHSH pair records and ordered sequential action on one carrier, then compare (i) signed weights plus inherited permutations on a product carrier, (ii) real matrix/projector realization, and (iii) complex matrix realization. The separator must be an observable composite, not a storage tag. If product carriers suffice, matrix necessity remains refuted; if not, record the exact failure boundary without calling it quantum mechanics.

```python
# CHECKER
from fractions import Fraction as F
from itertools import product
import sys

results = []

def record(cid, ok):
    results.append((cid, bool(ok)))

# Target pair correlations
c00 = F(20, 29)
c01 = F(20, 29)
c10 = F(21, 29)
c11 = F(-21, 29)
targets = [c00, c01, c10, c11]

# C-1: each individual pair record has a nonnegative two-product distribution
ok_ind = True
for c in targets:
    p_plus = (F(1) + c) / 2
    p_minus = (F(1) - c) / 2
    ok_ind = ok_ind and (-1 <= c <= 1) and p_plus >= 0 and p_minus >= 0 and p_plus + p_minus == 1
record("RW-038.C-1", ok_ind)

# C-2: pointwise Boolean CHSH bound and strict violation
vals = []
for a0, a1, b0, b1 in product((-1, 1), repeat=4):
    vals.append(a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1)
max_classical = max(vals)
min_classical = min(vals)
S = c00 + c01 + c10 - c11
ok_bound = (max_classical == 2 and min_classical == -2 and S == F(82, 29) and S > 2)
record("RW-038.C-2", ok_bound)

# C-3: no nonnegative global realization can attain the target
record("RW-038.C-3", max_classical <= 2 and S > 2)

# C-4: normalized signed weight with exact pair moments
weighted_rows = []
for a0, a1, b0, b1 in product((-1, 1), repeat=4):
    w = F(1, 16) * (F(1) + c00 * a0 * b0 + c01 * a0 * b1 +
                    c10 * a1 * b0 + c11 * a1 * b1)
    weighted_rows.append((a0, a1, b0, b1, w))

sum_w = sum((row[4] for row in weighted_rows), F(0))
m00 = sum((w * a0 * b0 for a0, a1, b0, b1, w in weighted_rows), F(0))
m01 = sum((w * a0 * b1 for a0, a1, b0, b1, w in weighted_rows), F(0))
m10 = sum((w * a1 * b0 for a0, a1, b0, b1, w in weighted_rows), F(0))
m11 = sum((w * a1 * b1 for a0, a1, b0, b1, w in weighted_rows), F(0))
min_w = min(row[4] for row in weighted_rows)
signed_ok = (sum_w == 1 and [m00, m01, m10, m11] == targets and min_w < 0)
record("RW-038.C-4", signed_ok)

# Matrix helpers
def mmul(A, B):
    return (
        (A[0][0] * B[0][0] + A[0][1] * B[1][0],
         A[0][0] * B[0][1] + A[0][1] * B[1][1]),
        (A[1][0] * B[0][0] + A[1][1] * B[1][0],
         A[1][0] * B[0][1] + A[1][1] * B[1][1])
    )

def mv(A, v):
    return (
        A[0][0] * v[0] + A[0][1] * v[1],
        A[1][0] * v[0] + A[1][1] * v[1]
    )

def dot(u, v):
    return u[0] * v[0] + u[1] * v[1]

def msub(A, B):
    return (
        (A[0][0] - B[0][0], A[0][1] - B[0][1]),
        (A[1][0] - B[1][0], A[1][1] - B[1][1])
    )

I2 = ((F(1), F(0)), (F(0), F(1)))

def is_involution_symmetric(M):
    return (M[0][1] == M[1][0] and
            mmul(M, M) == I2 and
            M[0][0] + M[1][1] == 0)

A0 = ((F(1), F(0)), (F(0), F(-1)))
A1 = ((F(0), F(1)), (F(1), F(0)))
B0 = ((F(20, 29), F(21, 29)), (F(21, 29), F(-20, 29)))
B1 = ((F(20, 29), F(-21, 29)), (F(-21, 29), F(-20, 29)))
e0 = (F(1), F(0))

def matrix_pair_expectation(A, B):
    return dot(e0, mv(A, mv(B, e0)))

matrix_moments = [
    matrix_pair_expectation(A0, B0),
    matrix_pair_expectation(A0, B1),
    matrix_pair_expectation(A1, B0),
    matrix_pair_expectation(A1, B1)
]
matrix_ok = (
    all(is_involution_symmetric(M) for M in (A0, A1, B0, B1)) and
    matrix_moments == targets
)
record("RW-038.C-5", matrix_ok)

# C-6: noncommutativity, ordered action, projections and residual
def plus_projection(O):
    return (
        ((I2[0][0] + O[0][0]) / 2, (I2[0][1] + O[0][1]) / 2),
        ((I2[1][0] + O[1][0]) / 2, (I2[1][1] + O[1][1]) / 2)
    )

P = plus_projection(A1)
Q = plus_projection(B0)

commutator_nonzero = mmul(A1, B0) != mmul(B0, A1)
ordered_vectors_differ = mv(A1, mv(B0, e0)) != mv(B0, mv(A1, e0))
projectors_idempotent = (mmul(P, P) == P and mmul(Q, Q) == Q)
Qe0 = mv(Q, e0)
residual_vector = mv(msub(I2, P), Qe0)
residual_norm_sq = residual_vector[0] * residual_vector[0] + residual_vector[1] * residual_vector[1]
projection_residual_nonzero = residual_norm_sq > 0

ok_c6 = (commutator_nonzero and ordered_vectors_differ and
         projectors_idempotent and projection_residual_nonzero)
record("RW-038.C-6", ok_c6)

# C-8: real signed and real matrix realizations suffice; complex/QM not forced
record("RW-038.C-8", signed_ok and matrix_ok)

# C-9: order sensitivity already available from total permutations on three states
perm_p = (1, 0, 2)  # swap 0 and 1
perm_q = (0, 2, 1)  # swap 1 and 2
# Apply p then q, versus q then p, to state 0
p_then_q = perm_q[perm_p[0]]
q_then_p = perm_p[perm_q[0]]
permutation_order_witness = (p_then_q != q_then_p)
record("RW-038.C-9", permutation_order_witness)

# Negative control: a corrupted non-symmetric matrix must be rejected
bad_matrix = ((F(1), F(1)), (F(0), F(-1)))
record("RW-038.NEG", not is_involution_symmetric(bad_matrix))

all_ok = True
for cid, ok in results:
    if ok:
        print("CHECK " + cid + ": PASS")
    else:
        print("CHECK " + cid + ": FAIL")
        all_ok = False

if not all_ok:
    sys.exit(1)
```

```lean
-- UNEXECUTED ILLUSTRATIVE LEAN TEXT; NOT CHECKED.
-- This run cannot execute Lean.
example : (82 : ℚ) / 29 > 2 := by
  norm_num
```

```json
{
  "walk": "RW-038",
  "demand": "D_PAIRJOINT: exhibit one carrier reusing four binary marks A0,A1,B0,B1 in both contexts where each occurs and realizing the four pair records 20/29, 20/29, 21/29, -21/29 under the chosen pair-evaluation semantics.",
  "existing_representation": "Finite local scalar comparison records, cycle defects, durations, and finite state maps with ordered path actions inherited through RW-037; no signed global mixing functional or context-dependent noncommuting operator carrier.",
  "branch_A": {
    "summary": "Context-indexed lists, deterministic Boolean assignments, or nonnegative mixtures/integer multiplicities over finite states.",
    "succeeds": "no",
    "why": "Context-indexed data violate shared-mark reuse. Every deterministic Boolean assignment has CHSH expression at most 2, and every nonnegative mixture preserves that bound, while the table requires 82/29 > 2."
  },
  "branch_B": {
    "lost_distinction": "The scalar record representation discards whether the same four records arise from a context-local listing, a normalized signed global functional, or a context-dependent noncommuting operator carrier.",
    "separating_witness": {
      "s": "The four pair entries 20/29,20/29,21/29,-21/29 with no shared-carrier realization.",
      "t": "The same four entries completed by the normalized 16-assignment signed weight w=(1/16)(1+20/29*a0*b0+20/29*a0*b1+21/29*a1*b0-21/29*a1*b1).",
      "q_equal": "Both map to the identical four scalar pair records in Q.",
      "demand_differs": "D_PAIRJOINT is absent for s and present for t; t also has negative entries, so it is signed rather than probabilistic."
    },
    "structure": "Candidate B1 adds a normalized real signed functional on the sixteen global assignments. Candidate B2 uses rational real symmetric 2x2 involutions and rank-one idempotent plus-projections on a two-dimensional vector. Complex scalar amplitudes add nothing for the real equations; global nonnegative Born weights remain excluded.",
    "comparison_maps": "Both candidates map to the same four real pair evaluations: signed sum over assignments versus real bilinear state expectation. The map preserves the four pair records but does not preserve positivity (signed) or a simultaneous Boolean valuation (matrix).",
    "preserved_demands": [
      "All four individual pair values",
      "Exact rational arithmetic for the finite table",
      "Shared reuse of A0,A1,B0,B1 within the chosen carrier"
    ],
    "newly_satisfied_demands": [
      "D_PAIRJOINT for the displayed four-record table",
      "D_ORDER in the matrix carrier, and D_IDEMPOTENT_EFFECT when plus-projections are used"
    ],
    "assumptions": [
      "Normalized real signed weights are admitted as a candidate functional.",
      "Real 2x2 symmetric involutions, a real vector state, and real bilinear expectation are admitted for the matrix candidate.",
      "Cross-candidate comparison uses only the common real pair observations; no physical quantum or probability interpretation is assumed."
    ],
    "information_lost": "Signed weights lose nonnegativity; matrix operators lose a single simultaneous ±1 assignment. Neither loss is declared physically or mathematically final.",
    "succeeds": "yes"
  },
  "preferred_branch": "B",
  "preferred_reason": "Branch A fails D_PAIRJOINT under nonnegative realistic semantics. The signed-measure candidate realizes the four records with fewer added operations than matrices or projections. Preference does not establish necessity or uniqueness; real matrices and projections are preserved as inequivalent alternatives.",
  "seats_invoked": [
    {
      "seat": "Begemot",
      "finding": "Generated signed-weight, real-matrix, projection, complex-amplitude, and context-indexed candidates."
    },
    {
      "seat": "Koroviev",
      "finding": "Rejected any inference from CHSH violation to quantum mechanics or from one successful carrier to necessity."
    },
    {
      "seat": "Polina",
      "finding": "Forced explicit shared-mark reuse in D_PAIRJOINT so that context listing cannot silently count as joint realization."
    },
    {
      "seat": "Annushka",
      "finding": "Provided the negative weight at a0=-1,b0=b1=1 and the corrupted-matrix negative control."
    },
    {
      "seat": "Margarita",
      "finding": "Preserved signed and matrix realizations as inequivalent under current comparisons."
    },
    {
      "seat": "Yeshua",
      "finding": "Kept all four local pair invariants intact during both candidate extensions."
    },
    {
      "seat": "Master",
      "finding": "Formalized the table, CHSH bound, signed Fourier weight, and rational matrix calculations."
    },
    {
      "seat": "Jeremy",
      "finding": "Required exact rational finite checks rather than approximate probability language."
    },
    {
      "seat": "Pilate",
      "finding": "Checked that matrix evaluation was not silently equated with a probability assignment and recorded the semantic difference."
    },
    {
      "seat": "Aphranius",
      "finding": "No independent host receipt is yet available; checker execution is left to the host."
    },
    {
      "seat": "Stravinsky",
      "finding": "Blocked repetition of the old cyclic-defect basin by routing to the four-record CHSH witness and signed/matrix alternatives."
    },
    {
      "seat": "Woland",
      "finding": "Routed to structural exploration for D_PAIRJOINT while leaving independent evaluation to the host."
    }
  ],
  "claims": [
    {
      "id": "RW-038.C-1",
      "status": "CHECKED",
      "text": "Each of the four pair records lies in [-1,1] and is individually realized by a nonnegative two-product binary distribution.",
      "checker_covers": true
    },
    {
      "id": "RW-038.C-2",
      "status": "PROVED",
      "text": "Every deterministic Boolean assignment and every nonnegative mixture has CHSH expression at most 2, while the table gives 82/29 > 2.",
      "checker_covers": true
    },
    {
      "id": "RW-038.C-3",
      "status": "PROVED",
      "text": "No single nonnegative probability distribution on four ±1 variables realizes all four pair records simultaneously.",
      "checker_covers": true
    },
    {
      "id": "RW-038.C-4",
      "status": "CHECKED",
      "text": "The 16-entry Fourier weight w is normalized, matches all four pair moments, and has negative entries.",
      "checker_covers": true
    },
    {
      "id": "RW-038.C-5",
      "status": "CHECKED",
      "text": "The four rational real symmetric matrices A0,A1,B0,B1 and e0 realize the same four pair records.",
      "checker_covers": true
    },
    {
      "id": "RW-038.C-6",
      "status": "CHECKED",
      "text": "A1 and B0 do not commute, ordered applications to e0 differ, plus-projections are idempotent, and the projection residual is nonzero.",
      "checker_covers": true
    },
    {
      "id": "RW-038.C-7",
      "status": "PROVED",
      "text": "Complex scalar weights add no capacity for the present real pair equations because their real parts already solve them; global nonnegative squared-modulus weights remain blocked by the CHSH bound.",
      "checker_covers": false
    },
    {
      "id": "RW-038.C-8",
      "status": "REFUTED",
      "text": "The present obstruction forces complex amplitudes, Hilbert-space semantics, or quantum mechanics.",
      "checker_covers": true
    },
    {
      "id": "RW-038.C-9",
      "status": "CHECKED",
      "text": "Order sensitivity is already realizable by three-state total permutations, so matrices are not necessary for order alone.",
      "checker_covers": true
    },
    {
      "id": "RW-038.C-10",
      "status": "OPEN",
      "text": "Whether any future coupled demand makes the matrix or projection realization necessary or minimal.",
      "checker_covers": false
    },
    {
      "id": "RW-038.C-11",
      "status": "ASSUMED",
      "text": "Cross-candidate comparison uses a common real-valued pair observation and grants no physical quantum, probability, metric, or curvature meaning.",
      "checker_covers": false
    }
  ],
  "imports_declared": [
    "Normalized real linear functional on sixteen Boolean assignments as an exploratory signed-measure candidate.",
    "Real 2x2 symmetric matrix algebra, real vector inner product, and rank-one plus-projections as exploratory candidates.",
    "No Hilbert-space dynamics, Born-rule physical claim, tensor product, geometry, gauge theory, or quantum interpretation is assumed or derived."
  ],
  "operads": [
    {
      "name": "OP-SEPARATE",
      "scope": "Finite four-record table and shared-carrier demand.",
      "evidence": "The same four Q records distinguish a context-local listing from a signed completed carrier.",
      "open_obligations": "No universal minimality claim."
    },
    {
      "name": "OP-EXHAUST",
      "scope": "Bounded domain of sixteen Boolean assignments and rational 2x2 matrices.",
      "evidence": "Exact enumeration establishes all Boolean CHSH values lie in {-2,2}.",
      "open_obligations": "Bounded exhaustion is not universal impossibility beyond the declared model."
    },
    {
      "name": "OP-LIFT",
      "scope": "Signed weight and real matrix/projector extensions.",
      "evidence": "Witnessed classical obstruction; additional capacity produces exact pair moments.",
      "open_obligations": "Necessity and minimality remain OPEN."
    },
    {
      "name": "OP-COUNTERMODEL",
      "scope": "Claims of quantum or complex necessity.",
      "evidence": "A rational signed measure and rational real 2x2 matrices both realize the table.",
      "open_obligations": "Test complex necessity under a future imaginary-output demand."
    }
  ],
  "antibodies": [
    {
      "name": "AB-NECESSITY",
      "scope": "Signed, matrix, projection, and complex claims.",
      "evidence": "Successful constructions do not imply uniqueness; signed, matrix, and product alternatives remain.",
      "open_obligations": "Future coupled demand must decide separation."
    },
    {
      "name": "AB-IMPORT",
      "scope": "Hilbert-space or quantum phrasing.",
      "evidence": "Matrix expectations and projections are finite algebra only; no QM semantics is derived.",
      "open_obligations": "Physical interpretation remains unlicensed."
    },
    {
      "name": "AB-NOVELTY",
      "scope": "Complex-amplitude novelty claim.",
      "evidence": "Real parts solve the real equations and real matrices already realize noncommutativity.",
      "open_obligations": "An admitted imaginary-valued demand could change this."
    },
    {
      "name": "AB-DEMAND-DRIFT",
      "scope": "Comparison of signed and matrix candidates.",
      "evidence": "D_PAIRJOINT was fixed as reuse and pair-value realization before candidate evaluation; semantic differences were recorded.",
      "open_obligations": "Future coupled demands must be stated before branch routing."
    },
    {
      "name": "AB-UNDERDETERMINATION",
      "scope": "Choice among signed, matrix, projection, and context-local structures.",
      "evidence": "Inequivalent carriers satisfy the same four pair observations.",
      "open_obligations": "Find an admitted demand separating them."
    },
    {
      "name": "AB-BASIN",
      "scope": "Avoiding another cyclic-defect refinement.",
      "evidence": "The walk introduced a four-context CHSH witness and signed/matrix carriers rather than renaming cycle defect.",
      "open_obligations": "Monitor RW-039 for repeated refinement."
    }
  ],
  "residuals": [
    "No necessity or minimality theorem for signed, matrix, or projection structures.",
    "No decision whether a single-carrier coupled CHSH-plus-order demand separates matrices from signed weights plus inherited permutations on a product carrier.",
    "No physical semantics for signed negativity, matrix expectation, or projection residual.",
    "No admitted demand presently requiring complex rather than real amplitudes.",
    "Host checker execution receipt and any Lean verification remain unavailable."
  ],
  "next_frontier": "RW-039: constrain the same four marks to support both the CHSH pair records and ordered sequential action on one carrier; compare signed weights plus inherited permutations on product carriers, real matrix/projector realization, and complex matrix realization using an observable ordered composite, not a storage tag.",
  "ledger_line": "RW-038: four-context table c00=20/29,c01=20/29,c10=21/29,c11=-21/29 has CHSH 82/29>2; no nonnegative global ±1 measure, signed Fourier weight exists; rational real 2x2 matrices and projections realize same and noncommute; complex/QM unnecessary; necessity OPEN; host receipt pending."
}
```