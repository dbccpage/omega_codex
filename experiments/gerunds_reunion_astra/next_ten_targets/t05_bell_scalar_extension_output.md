## 1. Existing result reused

**Yes. A CHSH score above two excludes a common nonnegative weighting of the sixteen response rows even when the weights can be arbitrary real numbers.** The reason is exact: the excess would require the *total weight on a specified eight rows* to be negative. No argument about rational approximation is needed.

**CHECKED — STRUCTURAL RESULT.** The following references are to the supplied source bodies at `omega_codex@c2459e8700cea40e0d9287dcf48fd0f267dbc50c`, not to a fresh build.

| Path | Declarations reused | Contribution |
|---|---|---|
| `lean4/WitnessedDifference/EmpiricalModel.lean` | `chshInt` | The canonical row score \(A_0B_0+A_0B_1+A_1B_0-A_1B_1\). |
| `lean4/WitnessedDifference/ChshRepairFloor.lean` | `Assign`, `allAssign`, `K`, `score_point`, `score_cons`, `local_score_bound`, `halfMix_marg`, `isoT`, `iso_score` | The sixteen rows, the cell-to-row score connection at integer scale, and an exact comparison table. |
| `lean4/WitnessedDifference/SignedBellReconstruction.lean` | `deterministic_chsh`, `signedSection` | The exact disjunction \(K=2\) or \(K=-2\), and the signed weight formula used in the countercontrol. |
| `lean4/WitnessedDifference/RationalFormTransport.lean` | `Scalar` | Identifies its carrier as `FiniteHermitianization.Q`. It is not a real scalar instance. |

G05 proposed the finite real-weight identity and gave a stochastic reduction on paper. G09 identified the repository mathematics for the rational case. The contribution here is the scalar-generic proof text, its explicit mathematical instantiation over \(\mathbb R\), and transport of the certificate to all eight orientations.

## 2. Precise missing connection

Excluding weights at every rational denominator is not, by itself, a Lean statement quantifying over real weights. The useful connection is that **only the row coefficients need to remain integers**. The weights, their sum, the score, and the deficit can all live in the scalar carrier.

There is also a short connection to the *delivered table*. For a common weighting \(w\), let
\[
P_{xy}(a,b)=\sum_{t:A_x(t)=a,\ B_y(t)=b}w_t.
\]
For orientation \(C\), write \(K_C(t)=\sum_{xy}C_{xy}A_x(t)B_y(t)\). Expanding the four finite cell sums gives
\[
S_C(P)=\sum_{xyab}C_{xy}ab\,P_{xy}(a,b)=\sum_t K_C(t)w_t.
\]
Each row contributes to exactly one outcome cell in each context. This is the real-scalar version of the calculation behind `score_point` and `score_cons`, not an assumption that the supplied table has a completion.

## 3. Exact statement and inputs (with explicit `Terms`)

| Terms | Status | Contribution |
|---|---|---|
| Two settings and two signed responses per wing; \(T=\{\pm1\}^4\) | CHOSEN | A finite comparison domain. A row is a candidate coupling, not four registrations. |
| Scalar carrier and numerical unit | CHOSEN | Use \(\mathbb R\) for probabilities. Addition, subtraction, order and integer multiples suffice for the row proof. |
| One \(w:T\to\mathbb R\) shared by all contexts; \(\sum_t w_t=1\) | CHOSEN | The weighting law and normalization are separate terms. No denominator or setting-frequency law is required. |
| \(w_t\ge0\) | CHOSEN for the exclusion | Used for the inequality, **not** for the deficit equality. |
| Exceptional context \((i,j)\) and overall sign bit \(g\) | CHOSEN | Give the four one-minus orientations and their four negatives. |
| Row deficit and oriented bound | FORCED_FROM(row scores, common weighting, normalization; nonnegativity for the bound) | A sound exclusion, not a converse completion test. |
| Application to apparatus; identification with an occurring experience | OWED separately | Physical calibration and phenomenal identification are not supplied by the weights. No clock offset, phase or physical boundary term enters the certificate. |

**PROVED on paper — STRUCTURAL RESULT.** Put \(C_{ij}=-1\) and the other three coefficients \(+1\), then multiply all four by \((-1)^g\). For each such \(C\), define
\[
M_C^-=\sum_{t:K_C(t)=-2}w_t.
\]
For arbitrary **signed** real weights,
\[
2\sum_t w_t-\sum_t K_C(t)w_t=4M_C^-.
\]
Consequently a normalized nonnegative completion of \(P\) must satisfy
\[
\boxed{\,2-S_C(P)=4M_C^-\ge0\,}
\]
for every orientation. The opposite orientation supplies the lower bound for the same statistic.

## 4. Proof or counterexample

For the canonical orientation, if \(B_0=B_1\), the row score is \(2A_0B_0\); otherwise \(B_1=-B_0\) and it is \(2A_1B_0\). Thus \(2-K\) is zero on the plus-score rows and four on the minus-score rows. Multiplying this **equality** by each weight and summing gives the deficit, with no sign restriction on the weights.

For exceptional context \((i,j)\), reorder Alice’s coordinates to \((A_{1-i},A_i)\) and Bob’s to \((B_{1-j},B_j)\). Negate both of Alice’s outputs if \(g=1\). This row map is its own inverse. Evaluating canonical `K` on the relabelled row gives exactly \(K_C\) on the original row: the canonical minus sign now multiplies \(A_iB_j\). In particular each orientation has eight minus-score rows, not a new set of sixteen coefficients needing a separate bound.

### Core-only Lean 4.33 proof text — NOT RUN

The imports are the pinned core-only repository modules. `act n x` is the integer multiple of a **scalar** `x`; neither `w` nor the conclusion has type `Int`. `Terms` lists the scalar laws used by the calculation rather than importing an analysis library.

```lean
import WitnessedDifference.ChshRepairFloor
import WitnessedDifference.SignedBellReconstruction

namespace T05
open WitnessedDifference.ChshRepairFloor
  (Assign allAssign alice bob sgn K isoT margZ totalZ negMass)

def relabel (i j g : Bool) (t : Assign) : Assign :=
  let f := fun b : Bool => if g then !b else b
  ⟨f (alice t (!i)), f (alice t i), bob t (!j), bob t j⟩

def coeff (i j g x y : Bool) : Int :=
  let d : Int := if (x == i && y == j) then -1 else 1
  if g then -d else d

def face (i j g : Bool) (t : Assign) : Int :=
  let e := fun x y => coeff i j g x y * sgn (alice t x) * sgn (bob t y)
  e false false + e false true + e true false + e true true

theorem transport (i j g : Bool) (t : Assign) :
    face i j g t = K (relabel i j g t) ∧
    relabel i j g (relabel i j g t) = t := by
  rcases t with ⟨a,b,c,d⟩
  revert i j g a b c d
  decide

theorem face_pm (i j g : Bool) (t : Assign) :
    face i j g t = 2 ∨ face i j g t = -2 := by
  rw [(transport i j g t).1]
  let z := relabel i j g t
  exact WitnessedDifference.SignedBellReconstruction.deterministic_chsh
    ⟨z.a0, z.a1, z.b0, z.b1⟩

universe u
structure Terms (R : Type u) [OfNat R 0] [Add R] [Sub R] [LE R] where
  act : Int → R → R
  actOne : ∀ x, act 1 x = x
  actZero : ∀ n, act n 0 = 0
  actAdd : ∀ n x y, act n (x+y) = act n x + act n y
  subAct : ∀ n m x, act n x - act m x = act (n-m) x
  subDiag : ∀ x : R, x-x = 0
  subPair : ∀ a b c d : R, (a+b)-(c+d) = (a-c)+(b-d)
  zeroNN : (0 : R) ≤ 0
  addNN : ∀ {a b : R}, 0 ≤ a → 0 ≤ b → 0 ≤ a+b
  actNN : ∀ {n : Int} {x : R}, 0 ≤ n → 0 ≤ x → 0 ≤ act n x
  leOfGap : ∀ {a b : R}, 0 ≤ b-a → a ≤ b

variable {R : Type u} [OfNat R 0] [Add R] [Sub R] [LE R]

def sumR (f : Assign → R) : List Assign → R
  | [] => 0
  | t :: l => f t + sumR f l

private theorem rowGap (D : Terms R) (k : Int) (x : R)
    (hk : k = 2 ∨ k = -2) :
    D.act 2 x - D.act k x = D.act 4 (if k = -2 then x else 0) := by
  rcases hk with rfl | rfl
  · simp only [if_neg (by decide : (2 : Int) ≠ -2), D.subDiag, D.actZero]
  · simp only [if_pos rfl, D.subAct]

theorem gapList (D : Terms R) (k : Assign → Int)
    (hk : ∀ t, k t = 2 ∨ k t = -2) (w : Assign → R) (l : List Assign) :
    D.act 2 (sumR w l) - sumR (fun t => D.act (k t) (w t)) l =
      D.act 4 (sumR (fun t => if k t = -2 then w t else 0) l) := by
  induction l with
  | nil => simp only [sumR, D.actZero, D.subDiag]
  | cons t l ih =>
    simp only [sumR, D.actAdd, D.subPair, rowGap D (k t) (w t) (hk t), ih]

private theorem sumNN (D : Terms R) (f : Assign → R) (l : List Assign)
    (hf : ∀ t, 0 ≤ f t) : 0 ≤ sumR f l := by
  induction l with
  | nil => exact D.zeroNN
  | cons t l ih => exact D.addNN (hf t) ih

def scoreW (D : Terms R) (k : Assign → Int) (w : Assign → R) : R :=
  sumR (fun t => D.act (k t) (w t)) allAssign

def minusMass (k : Assign → Int) (w : Assign → R) : R :=
  sumR (fun t => if k t = -2 then w t else 0) allAssign

theorem allFaces [OfNat R 1] (D : Terms R) (i j g : Bool)
    (w : Assign → R) (norm : sumR w allAssign = 1) :
    D.act 2 1 - scoreW D (face i j g) w = D.act 4 (minusMass (face i j g) w) ∧
    ((∀ t, 0 ≤ w t) → scoreW D (face i j g) w ≤ D.act 2 1) := by
  let k := face i j g
  have e := gapList D k (face_pm i j g) w allAssign
  rw [norm] at e
  have h : D.act 2 1 - scoreW D k w = D.act 4 (minusMass k w) := e
  refine ⟨h, ?_⟩
  intro hw
  apply D.leOfGap
  change 0 ≤ D.act 2 1 - scoreW D k w
  rw [h]
  apply D.actNN (by decide : (0 : Int) ≤ 4)
  change 0 ≤ sumR (fun t => if k t = -2 then w t else 0) allAssign
  apply sumNN D
  intro t
  split
  · exact hw t
  · exact D.zeroNN

def signed48 : List (Int × Assign) :=
  allAssign.map fun t => (3 + 2 * K t, t)

theorem signedControl :
    totalZ signed48 = 48 ∧ negMass signed48 = 8 ∧
    ∀ j : Fin 16, margZ signed48 j.val = 4 * isoT 3 2 j.val := by decide

#print axioms allFaces
#print axioms signedControl
end T05
```

**Required scalar instantiation.** On paper take \(R=\mathbb R\), its ordinary \(0,1,+,-,\le\), and `act n x` \(=\iota(n)x\) for the integer embedding \(\iota:\mathbb Z\to\mathbb R\). The four `act` equalities follow from \(1x=x\), \(n0=0\), distributivity, and \(\iota(n-m)=\iota(n)-\iota(m)\). `subDiag` and `subPair` are real additive identities. The nonnegative reals contain zero and are closed under addition and multiplication, and \(\iota(n)\ge0\) for \(n\ge0\). Adding \(a\) to \(0\le b-a\) gives `leOfGap`. This supplies every field without assuming a Bell inequality. For instance, canonical weights \(\sqrt2/2\) on \(--++\) and \(1-\sqrt2/2\) on \(++++\), zero elsewhere, give \(2-S=2\sqrt2\).

### Worked exclusion and signed countercontrol

For G09’s `isoT 3 2` divided by 12, the three ordinary contexts have probabilities \((5,1,1,5)/12\) in order \(++,+-,-+,--\); the exceptional context has \((1,5,5,1)/12\). The correlations are \(2/3,2/3,2/3,-2/3\). Hence \(S=8/3\), and **any real completion must have \(M^-=-1/6\)**. That excludes a nonnegative completion.

Dropping nonnegativity recovers **the same cells**, not just the same score. Use `signedSection`’s formula \(w_t=(3+2K(t))/48\): eight weights \(7/48\) and eight weights \(-1/48\), summing to one. For a cell of canonical coefficient \(c=\pm1\), `halfMix_marg` at one counts \(2+c\) compatible plus-score rows. Of the four compatible rows, the other \(2-c\) are minus-score rows. The cell weight is therefore
\[
\frac{7(2+c)-(2-c)}{48}=\frac{3+2c}{12}.
\]
Here the **signed sum** on minus-score rows is \(-1/6\); the **negative mass**, counted as a positive cost, is \(1/6\). The equality survives. The claim that normalization and nonnegative *cells* suffice for the bound on a signed completion is **REFUTED — STRUCTURAL RESULT**.

## 5. Actual verification evidence

- **CHECKED:** supplied root `AGENTS.md`, the declaration bodies identified above, and exact arithmetic on paper. The signed fixture calculation covers all sixteen cells through the two coefficient cases. The proposed finite `transport` decision ranges over eight orientations and sixteen rows, not over scalar values.
- **PROVED on paper:** the real-weight identity, its eight oriented exclusions, and the signed countercontrol. **Lean/kernel, Rust, shell commands, dependency printouts: NOT RUN.** No fresh machine receipt, exit status, or checker hash.
- **Host boundary:** the supplied code exposes integer Bell coefficients and a separate rational scalar. It supplies no named Lean real carrier with the operations and laws needed to construct `Terms` for that carrier. The mathematical real instance is given above; a concrete Lean `Real` adapter is **NOT_IMPLEMENTED** here, and kernel acceptance of the scratch text is **NOT_PROVED** by this call.
- `CONTRIBUTING.md`, further directory instructions, the checkout, and the installed toolchain were **NOT_INSPECTED**. Earlier build reports remain attributed to the earlier assessment. No edits, pilot, delegated calls, or repair calls. Spend, elapsed time, and runtime configuration: unavailable.

## 6. Remaining interpretive obligation

**Strongest modeling objection:** who supplied *one* weighting for all settings? Four separate context laws do not supply it. Indeed, for any normalized nonnegative \(P_{xy}\), a setting-dependent weighting \(w^{xy}_t=P_{xy}(A_x(t),B_y(t))/4\) reproduces that context: each selected outcome pair occurs on four rows. Even the excluded fixture passes that different task.

For a stochastic local interpretation, take as **ASSUMED terms** one setting-independent probability measure \(\rho\), measurable normalized nonnegative local kernels \(p_x(a\mid\lambda),q_y(b\mid\lambda)\), and local factorization with those kernels. If reading setting conditionals from a joint law, each setting pair must have positive probability. Then set
\[
w_t=\int p_0(A_0(t)\mid\lambda)p_1(A_1(t)\mid\lambda)
           q_0(B_0(t)\mid\lambda)q_1(B_1(t)\mid\lambda)\,d\rho(\lambda).
\]
Summing all rows gives one; fixing two selected coordinates and summing the other two gives \(\int p_x(a\mid\lambda)q_y(b\mid\lambda)\,d\rho\), the required cell. This is a **PROVED conditional STRUCTURAL RESULT on paper**, not a term of the finite Lean theorem. The product constructs a coupling; it does not assert four outcomes occurred. The pinned `fine_forward` handles finite, integer-scaled response data, not this measure-level statement.

Jeremy’s **FIRST-PERSON ANCHOR** is distinguishing as an occurring act, including its particular manner of being present. On G05’s main route P that manner has explicit experiential starting meaning (**ASSUMED — PHENOMENAL STARTING TERM**). The serious alternative U gives occurring distinction priority in the *order of specification*, not in physical time; its dual reading remains a **CONJECTURE — BRIDGE CLAIM**. Route D owes a derivation without that experiential starting meaning. Presence, character, felt unity, participation and continuity are **NOT_DERIVABLE_UNDER_STATED_TERMS** from this score calculation. Neither the commentary attributed to Claude Fable 5.2 nor the unattributed Track P proposal is evidence for the weighting law. Jeremy’s AGI/ASI objection remains his stated position, not a consequence of CHSH.

**Stopping verdict:** stop at the scalar certificate. **One bounded next action:** in an authorized read-only environment at the pin, consult the contribution instructions and type-check this single scratch text against the pinned modules, retaining its exact text, build output and dependency printouts as the receipt.

### Executive handoff

The rational denominator was not the source of the Bell exclusion. For each of eight CHSH orientations, the deficit below two is four times the weight on the eight minus-score rows. The identity holds for signed real weights; nonnegativity supplies the bound. G09’s full-support table would need \(-1/6\) on those rows. A signed coupling with exactly that sum reproduces every cell.

The packet supplies a scalar-generic Lean candidate and its real instantiation on paper, not a kernel receipt for a named Lean real type. A stochastic application needs a common setting-independent measure and local factorization. A physical application needs evidence for its trial protocol, and an experiential reading needs its own terms. None of those follow from receiving the table intact.