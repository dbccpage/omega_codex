## 1. Existing result reused

**Target and conclusion.** Can the four setting-pair tables be read from one lottery over local response rows? **Yes, exactly when all eight CHSH bounds hold**, provided each table is nonnegative, each has total probability one, and the tables agree on their shared single-wing marginals. There is a constructive test: find a range for the unmeasured \(B_0,B_1\) joint from each Alice setting, intersect the two ranges, then build the sixteen weights. For integer cell counts at a common positive scale \(D\), the construction works **at \(D\) itself**.

This is **PROVED — STRUCTURAL RESULT** on paper below. It is the binary two-setting benchmark of [Arthur Fine, “Hidden Variables, Joint Probability, and the Bell Inequalities,” *Phys. Rev. Lett.* **48**, 291 (1982)](https://doi.org/10.1103/PhysRevLett.48.291), not a new Bell theorem. The Lean text below is a proposed formalization, not a kernel receipt.

**CHECKED — STRUCTURAL RESULT:** the following distinctions are visible in the supplied source bodies. The pin for every path in this table is `c2459e8700cea40e0d9287dcf48fd0f267dbc50c`; the path prefix is `lean4/WitnessedDifference/`.

| Path | Declarations reused or compared | Scope |
|---|---|---|
| `ChshRepairFloor.lean` | `Assign`, `agree`, `marg`, `total`, `IsLocal`, `local_score_bound`, `local_context_total`, `allAssign` | Already defines the desired integer output witness. `fine_forward` starts with a stochastic model; `local_iff_stochastic` re-encodes a model. Neither constructs one from passing inequalities. |
| `NoSignallingCore.lean` | `aliceMarg`, `bobMarg`, `NoSignalling`, `sigTable_refused` | Supplies the two overlap checks and a signalling control. No probability normalization is built into `NoSignalling`. |
| `NoisyTriangleMarginals.lean`; `BellFragmentBoundary.lean`; `BellFragmentGluing.lean` | `positive_joint_iff`, `first_fragment_interval`, `second_fragment_interval`, `fragments_iff_boundary_preserving_joint`, `glued_marginals` | Reuse the **shared boundary** construction. The triangle result has uniform one-bit marginals; the Bell fragment formulas concern the isotropic report. |
| `SignedBellReconstruction.lean` | `deterministic_chsh`, `binary_cell_from_moments`, `report_section`, `section_negativity_need_not_be_minimal` | Reuse deterministic soundness and the fact that the binary cells are fixed by the reported marginals and correlation. A signed section with a negative entry does not decide positive feasibility. |
| `LocalGlobalObstructionSchema.lean` | `LocalGlobalSystem`, `CompleteLocalGlobalSystem`, `global_iff_obstruction_empty` | Supplies the packaging *after* the constructive implication. There is no overlap field in `LocalGlobalSystem`. |

G05 proposed the protocol and the local bound. G09 identified the repository representation and the two fixtures. The team report identified the blind spot of the standard score. The contribution proposed here is the general, biased-marginal interval calculation and its map back to `IsLocal`, not a replacement for those results.

## 2. Precise missing connection

From \(P(A_x,B_0)\) and \(P(A_x,B_1)\), each \(x\) permits a range of values for
\[
t=\operatorname{mass}(B_0=+,B_1=+).
\]
It is not enough that each range be nonempty. **The same \(t\) must work twice.** Because the two Bob singles are already fixed, agreeing on this one number means agreeing on all four cells of the \(B_0,B_1\) boundary.

The missing connection has two parts:

1. Show that the *cross*-comparisons of the two ranges add exactly eight CHSH inequalities, even with biased singles.
2. Given a common \(t\), join the fragments without dividing by a boundary probability. This handles zero cells and preserves the input integer scale.

For the schema, fix valid input terms. Take `GlobalSec` to be lists with the `total` and sixteen `marg` equations of `IsLocal`; `restrict` reads the four cells of a context. Take `ObstructionWitness` to be an orientation together with its strict violation. On integer inputs each comparison is decidable. If there is no such witness, the construction below supplies `complete_gluing`. This schema adapter is **NOT_IMPLEMENTED** here. Applied to unrestricted raw tables without a validity check, that choice of obstruction would be wrong.

## 3. Exact statement and inputs (with explicit `Terms`)

Use masses with total \(N\) **per context**: \(N=1\) for probabilities or \(N=D>0\) for cleared counts. Settings are \(x,y\in\{0,1\}\); the positive outcome is bit 1. At the repository interface the cell index is \(8x+4y+2a+b\). In particular, display order \((++,+-,-+,--)\) uses offsets \(3,2,1,0\).

| Terms | Contribution | Evidence; role |
|---|---|---|
| **CHOSEN:** four contexts, two outcomes per setting, finite carrier \((A_0,A_1,B_0,B_1)\) | One candidate row is an undecomposed instance in this model, not a claim of four registrations. | ASSUMED; STRUCTURAL RESULT |
| **CHOSEN:** additive nonnegative masses, total \(N>0\) per context, equal singles on overlaps | Defines the valid inputs; permits zeros and biased singles. \(D\) is a numerical scale. | ASSUMED; STRUCTURAL RESULT |
| **CHOSEN:** a completion uses one weighting for all settings, and reads just the two selected coordinates | Defines the comparison class. The weighting is to be found, not supplied as a law of occurrence. | ASSUMED; STRUCTURAL RESULT |
| **CHOSEN:** signed product readout; **FORCED_FROM**(binary signs, four-setting cycle): the eight odd-sign bounds for a completion | Fixes each statistic and its orientation. | PROVED; STRUCTURAL RESULT |
| **FORCED_FROM**(input cells, overlap, binary slice constraints): the two allowed boundary intervals. **CHOSEN:** their larger lower endpoint and the slice tie rules below | The intervals test feasibility; the tie rules select one witness, not a unique reconstruction. | PROVED for the intervals and witness; STRUCTURAL RESULT |
| **OWED:** physical calibration of a trial and its record; separately, identification with an occurring manner of presence | Neither is a numerical scale or a \(B_0,B_1\) boundary term. No clock offset, phase, dynamical boundary term, or spacetime enters the coupling. | NOT_PROVED; PHYSICAL BENCHMARK and BRIDGE CLAIM, respectively |

Write \(e_{xy}=P_{xy}(++)-P_{xy}(+-)-P_{xy}(-+)+P_{xy}(--)\) in mass units; the normalized correlator is \(E_{xy}=e_{xy}/N\). The exact claim is
\[
\begin{split}
&\exists\,w_{a_0a_1b_0b_1}\ge0:\quad
\sum w=N,\quad
\sum_{\{z:z_{A_x}=a,\,z_{B_y}=b\}}w_z=P_{xy}(a,b)
\quad\text{for every cell}\\
&\hspace{15mm}\Longleftrightarrow\quad
\sum_{xy}\epsilon_{xy}e_{xy}\le 2N
\quad\text{for each }\epsilon\in\{-1,1\}^4,\ \prod_{xy}\epsilon_{xy}=-1 .
\end{split}
\]
The inequalities are non-strict. For real probability inputs this is a formula for real weights. For `Nat → Int` input at \(D\), the left side can be taken to be exactly `IsLocal D p`.

## 4. Proof or counterexample

### Necessity

On each assignment \(z\), the four products \(A_xB_y\) have product \(+1\). After multiplication by an odd-sign orientation they have product \(-1\), so their sum is \(2\) or \(-2\). Weighting the upper bound by the nonnegative \(w_z\) gives \(2N\). Normalization and equal singles also follow by summing the indicated cells. This calculation uses neither uniform singles nor a distribution of setting frequencies.

### Constructive sufficiency

Use the following four-cell operation throughout. A binary table with mass \(m\), positive single masses \(r,s\), and \(++\) mass \(k\) is, in display order,
\[
C(m,r,s,k)=(k,\ r-k,\ s-k,\ m-r-s+k).
\]
Its exact interval for \(k\) is \([\max(0,r+s-m),\min(r,s)]\).

Let \(b,c\) be the positive masses of \(B_0,B_1\). For a fixed \(x\), write \(a=P(A_x=+)\), \(r=P_{x0}(++)\), \(s=P_{x1}(++)\), in mass units. On the \(A_x=+\) slice the three inputs to \(C\) are \((a,r,s)\); on the minus slice they are \((N-a,b-r,c-s)\). Denote the two intervals by \([l_+,h_+]\) and \([l_-,h_-]\). They are nonempty by the input cell bounds. The possible totals \(t\) form
\[
[L_x,H_x]=[l_++l_-,h_++h_-].
\]
Indeed for any \(t\) in this interval take
\[
k_+=\max(l_+,t-h_-),\qquad k_-=t-k_+ .
\]
Both slice intervals are respected. This also establishes that there are no skipped **integer** totals inside the integer interval.

Here is the elimination step that makes the test complete. Put \(q=b+c-N\), \(X_x=r+s-a\). Expanding the endpoints gives
\[
L_x=\max(0,q,X_x,q-X_x),\qquad
H_x=\min(b,c,c+r-s,b-r+s).
\]
To compare \(L_x\) with \(H_z\) for \(z=1-x\):

- \(0,q\le H_z\) already, since \(0,q\le L_z\le H_z\).
- \(L_x\le b,c\) already, since \(L_x\le H_x\le b,c\).
- This leaves two lower entries against two upper entries. Using \(e_{xy}=N-2(a+P(B_y=+))+4P_{xy}(++)\), four times those lower entries are \(2q\pm(e_{x0}+e_{x1})\); four times the two upper entries for \(z\) are \(2(b+c)\pm(e_{z0}-e_{z1})\).

Thus the four remaining comparisons are precisely
\[
\sigma(e_{x0}+e_{x1})+\delta(e_{z0}-e_{z1})\le2N,\qquad
\sigma,\delta\in\{-1,1\}.
\]
Choosing each \(x\) as the equal-sign row gives all eight, with no duplicate: an odd-sign orientation has one equal-sign row and one opposite-sign row.

Choose \(t=\max(L_0,L_1)\). The eight comparisons put \(t\) below both upper endpoints. Form both fragments with the slice formula. Their sums over Alice are the *same* table \(C(N,b,c,t)\). At each Bob pair let its mass be \(m\) and its two Alice-positive fragment masses be \(u,v\). Use
\[
                         C(m,u,v,\min(u,v))
\]
as the table of \(A_0,A_1\) at that pair. Since \(0\le u,v\le m\), all entries are nonnegative. Its row and column sums return the two fragments; summing the unused Bob coordinate returns each original context. If \(m=0\), all four entries are zero. This supplies the sixteen weights.

**Denominator conclusion — PROVED; STRUCTURAL RESULT.** Only sums, differences, maxima and minima were used to construct weights. On a feasible probability table, a positive integer \(D\) supports a Nat-weighted representation **if and only if all \(D P_{xy}(a,b)\) are integers**. Necessity follows because each cell is a sum of row counts; sufficiency is the construction just given on those counts. This is stronger than clearing the denominators of an unspecified rational witness. It does not turn irrational cells into integer data at a finite scale.

### Worked feasible example and strongest representation objection

At \(D=5\), take \(b=3,c=2\). Use \((a,r,s)=(3,2,2)\) for \(x=0\) and \((2,1,0)\) for \(x=1\). The context numerators in display order are
\[
(2,1,1,1),\quad (2,1,0,2),\quad (1,1,2,1),\quad (0,2,2,1).
\]
The \(e\)'s are \((1,3,-1,-3)\); the largest oriented score numerator is \(6\le10\). Both \(t\)-intervals are \([1,2]\). At \(t=1\) the boundary has masses \((1,2,1,1)\). The construction gives **one count on each** of
\[
1011,\quad 1110,\quad 0010,\quad 1001,\quad 0100
\]
in \(A_0 A_1 B_0 B_1\) bit order, zero elsewhere. For instance the \(x=1,y=1\) readout has no \(++\), two \(+-\), two \(-+\) and one \(--\).

**Objection:** joining the fragments by conditional independence would suggest that native-scale existence has not been shown. In this example the \(B_0B_1=+-\) fibre has \(m=2\) and \(u=v=1\). Product gluing puts \(1/2\) **count** in each Alice cell there. That is a probability witness, but not counts at \(5\). The last \(C\) in the proof instead puts one count in \(++\) and one in \(--\). Conditional independence of the two unmeasured Alice responses was never a term of `IsLocal`.

### Rejection controls

**CHECKED on paper; STRUCTURAL RESULT.**

| Input | What passes | What fails |
|---|---|---|
| \(D=12\); \(00,10,11:(5,1,1,5)\), \(01:(1,5,5,1)\) | Normalization, positivity, overlaps, and standard \(S=0\) | \(E=(2/3,-2/3,2/3,2/3)\). Signs \((+,-,+,+)\) give \(32/12=8/3\). The one-orientation criterion is **REFUTED**. |
| All cells zero at claimed \(D=1\) | Nonnegativity, overlaps, all eight scores zero | Each context has total zero. |
| Every context \((3,1,1,-1)\) at \(D=4\) | Normalization, overlaps, all eight scores zero | Negative \(--\) cell. |
| `sigTable` at \(D=1\): \(a=y,\ b=0\) in bit notation | Nonnegativity, normalization, \(e=(1,-1,1,-1)\), all eight bounds | Alice's marginal changes with \(y\). |

### Lean 4.33 core-only scratch text — NOT RUN

This targets the supplied `IsLocal` directly. The `Terms` input takes the existing overlap proposition, not a statement of feasibility. `witness` is data; the proposed `witness_spec` concerns that particular list.

```lean
import WitnessedDifference.ChshRepairFloor
import WitnessedDifference.NoSignallingCore

namespace T07
open WitnessedDifference.ChshRepairFloor
open WitnessedDifference.NoSignallingCore
  (NoSignalling aliceMarg bobMarg sumRange sigTable checkNoSignalling)

def bit (x : Bool) : Nat := if x then 1 else 0
def key (x y a b : Nat) := 8*x + 4*y + 2*a + b
def raw (p : Nat → Int) (x y a b : Nat) := p (key x y a b)
def q (p : Nat → Int) (x y a b : Bool) :=
  raw p (bit x) (bit y) (bit a) (bit b)

private theorem bitLt (x : Bool) : bit x < 2 := by cases x <;> decide
private theorem keyLt : ∀ x y a b : Bool,
    key (bit x) (bit y) (bit a) (bit b) < 16 := by decide
private theorem keyBack : ∀ j : Nat, j < 16 →
    key (bit (xb j)) (bit (yb j)) (bit (ab j)) (bit (bb j)) = j := by decide

structure Terms (D : Nat) (p : Nat → Int) : Prop where
  pos : 0 < D
  nn : ∀ j, j < 16 → 0 ≤ p j
  norm : ∀ k, k < 4 → ctxTotal p k = D
  overlap : NoSignalling 2 2 2 2 (raw p)

def corr (p : Nat → Int) (x y : Bool) :=
  q p x y true true - q p x y true false -
    q p x y false true + q p x y false false
def flip (i : Bool) (v : Int) := if i then -v else v
def orient (p : Nat → Int) (x i j : Bool) :=
  flip i (corr p x false + corr p x true) +
  flip j (corr p (!x) false - corr p (!x) true)
def Eight (n : Int) (p : Nat → Int) : Prop :=
  ∀ x i j : Bool, orient p x i j ≤ 2*n

private theorem point (z : Assign) (x i j : Bool) :
    orient (ind z) x i j ≤ 2 := by
  rcases z with ⟨a,b,c,d⟩
  revert a b c d x i j
  decide

private theorem consOrient (w : Nat) (z : Assign) (m : List (Nat × Assign))
    (x i j : Bool) :
    orient (marg ((w,z)::m)) x i j =
      (w : Int) * orient (ind z) x i j + orient (marg m) x i j := by
  have step (k : Nat) : marg ((w,z)::m) k = (w : Int)*ind z k + marg m k := by
    cases h : agree z k <;> simp [marg, ind, h]
  cases i <;> cases j <;>
    simp [orient, flip, corr, q, raw, step, Int.mul_add, Int.mul_sub, Int.mul_neg] <;>
    omega

private theorem listEight (m : List (Nat × Assign)) : Eight (total m) (marg m) := by
  induction m with
  | nil => intro x i j; cases x <;> cases i <;> cases j <;> decide
  | cons e m ih =>
    rcases e with ⟨w,z⟩
    intro x i j
    have h := ih x i j
    have k := Int.mul_le_mul_of_nonneg_left (point z x i j) (Int.natCast_nonneg w)
    rw [consOrient]
    simp only [total, Int.natCast_add]
    omega

theorem necessary {D p} (h : IsLocal D p) : Eight D p := by
  rcases h with ⟨m,hd,hc⟩
  have qr (x y a b : Bool) : q p x y a b = q (marg m) x y a b :=
    hc _ (keyLt x y a b)
  intro x i j
  simpa only [orient, corr, qr, ← hd] using listEight m x i j

def cell (n r s k : Int) : Bool → Bool → Int
  | true,  true  => k
  | true,  false => r-k
  | false, true  => s-k
  | false, false => n-r-s+k

structure Row where
  a : Int
  r : Int
  s : Int

def am (p : Nat → Int) (x y : Bool) := q p x y true false + q p x y true true
def bm (p : Nat → Int) (x y : Bool) := q p x y false true + q p x y true true
def line (p : Nat → Int) (x : Bool) : Row :=
  ⟨am p x false, q p x false true true, q p x true true true⟩
def col (p : Nat → Int) (y : Bool) := bm p false y
def hit (v : Row) (y : Bool) := if y then v.s else v.r

private theorem decoded {D p} (T : Terms D p) (x y a b : Bool) :
    q p x y a b = cell D (line p x).a (col p y) (hit (line p x) y) a b := by
  have hh : hit (line p x) y = q p x y true true := by cases y <;> rfl
  rw [hh]
  change q p x y a b = cell D (am p x false) (bm p false y) (q p x y true true) a b
  have ha : am p x y = am p x false := by
    have h := T.overlap.alice_indep (bit x) (bit y) 0 1
      (bitLt x) (bitLt y) (by decide) (by decide)
    simpa [am, q, bit, aliceMarg, sumRange, show List.range 2 = [0,1] from rfl] using h
  have hb : bm p x y = bm p false y := by
    have h := T.overlap.bob_indep (bit x) 0 (bit y) 1
      (bitLt x) (by decide) (bitLt y) (by decide)
    simpa [bm, q, bit, bobMarg, sumRange, show List.range 2 = [0,1] from rfl] using h
  have hn : q p x y false false + q p x y false true +
      q p x y true false + q p x y true true = (D : Int) := by
    have hk : 2*bit x + bit y < 4 := by
      have hx := bitLt x
      have hy := bitLt y
      omega
    have h := T.norm _ hk
    cases x <;> cases y <;> exact h
  simp only [am,bm] at ha hb ⊢
  cases a <;> cases b <;> dsimp only [cell] <;> omega

def Fit (n a b k : Int) : Prop :=
  0 ≤ k ∧ 0 ≤ a-k ∧ 0 ≤ b-k ∧ 0 ≤ n-a-b+k
def Valid (n b c : Int) (v : Row) : Prop :=
  Fit n v.a b v.r ∧ Fit n v.a c v.s

private theorem valid {D p} (T : Terms D p) (x : Bool) :
    Valid D (col p false) (col p true) (line p x) := by
  have g (y : Bool) : Fit D (line p x).a (col p y) (hit (line p x) y) := by
    have h (a b : Bool) : 0 ≤ cell D (line p x).a (col p y) (hit (line p x) y) a b := by
      rw [← decoded T x y a b]
      exact T.nn _ (keyLt x y a b)
    exact ⟨h true true, h true false, h false true, h false false⟩
  exact ⟨g false, g true⟩

def E (n b c : Int) (v : Row) (y : Bool) :=
  n - 2*(v.a + (if y then c else b)) + 4*hit v y

private theorem corrEq {D p} (T : Terms D p) (x y : Bool) :
    corr p x y = E D (col p false) (col p true) (line p x) y := by
  unfold corr
  rw [decoded T x y true true, decoded T x y true false,
      decoded T x y false true, decoded T x y false false]
  cases y <;> simp [cell,E,hit] <;> omega

def lo (m r s : Int) := max 0 (r+s-m)
def L (n b c : Int) (v : Row) :=
  lo v.a v.r v.s + lo (n-v.a) (b-v.r) (c-v.s)
def H (b c : Int) (v : Row) := min v.r v.s + min (b-v.r) (c-v.s)

private theorem own {n b c v} (h : Valid n b c v) : L n b c v ≤ H b c v := by
  rcases h with ⟨⟨a1,a2,a3,a4⟩,⟨a5,a6,a7,a8⟩⟩
  unfold L H lo
  omega

private theorem cross {n b c u v} (hu : Valid n b c u) (hv : Valid n b c v)
    (h : ∀ i j : Bool, flip i (E n b c u false + E n b c u true) +
        flip j (E n b c v false - E n b c v true) ≤ 2*n) :
    L n b c u ≤ H b c v := by
  rcases hu with ⟨⟨a1,a2,a3,a4⟩,⟨a5,a6,a7,a8⟩⟩
  rcases hv with ⟨⟨b1,b2,b3,b4⟩,⟨b5,b6,b7,b8⟩⟩
  have h0 := h false false
  have h1 := h false true
  have h2 := h true false
  have h3 := h true true
  simp [flip,E,hit] at h0 h1 h2 h3
  unfold L H lo
  omega

def boundary (n b c : Int) (r : Bool → Row) :=
  max (L n b c (r false)) (L n b c (r true))
def part (n k : Int) (a : Bool) := if a then k else n-k
def topPart (b c t : Int) (v : Row) :=
  max (lo v.a v.r v.s) (t - min (b-v.r) (c-v.s))
def frag (n b c t : Int) (v : Row) (a i j : Bool) :=
  cell (part n v.a a) (part b v.r a) (part c v.s a)
    (part t (topPart b c t v) a) i j

private theorem fragNN {n b c t v} (hv : Valid n b c v)
    (ht : L n b c v ≤ t ∧ t ≤ H b c v) (a i j : Bool) :
    0 ≤ frag n b c t v a i j := by
  rcases hv with ⟨⟨a1,a2,a3,a4⟩,⟨a5,a6,a7,a8⟩⟩
  rcases ht with ⟨hl,hh⟩
  simp only [L,H,lo] at hl hh
  cases a <;> cases i <;> cases j <;>
    simp [frag,cell,part,topPart,lo] <;> omega

private theorem fragSum (n b c t : Int) (v : Row) (i j : Bool) :
    frag n b c t v false i j + frag n b c t v true i j = cell n b c t i j := by
  cases i <;> cases j <;> simp [frag,cell,part] <;> omega

def yRead (f : Bool → Bool → Int) (y o : Bool) :=
  if y then f false o + f true o else f o false + f o true

private theorem fragRead (n b c t : Int) (v : Row) (a y o : Bool) :
    yRead (frag n b c t v a) y o =
      cell n v.a (if y then c else b) (hit v y) a o := by
  cases a <;> cases y <;> cases o <;> simp [yRead,frag,cell,part,hit] <;> omega

def joint (n b c t : Int) (r : Bool → Row) (z : Assign) :=
  let m := cell n b c t z.b0 z.b1
  let u := frag n b c t (r false) true z.b0 z.b1
  let v := frag n b c t (r true) true z.b0 z.b1
  cell m u v (min u v) z.a0 z.a1

private theorem minNN {m u v : Int} (hu : 0 ≤ u ∧ u ≤ m) (hv : 0 ≤ v ∧ v ≤ m)
    (a b : Bool) : 0 ≤ cell m u v (min u v) a b := by
  rcases hu with ⟨h1,h2⟩
  rcases hv with ⟨h3,h4⟩
  cases a <;> cases b <;> dsimp [cell] <;> omega

private theorem jointNN {n b c t : Int} {r : Bool → Row}
    (hv : ∀ x, Valid n b c (r x))
    (ht : ∀ x, L n b c (r x) ≤ t ∧ t ≤ H b c (r x)) (z : Assign) :
    0 ≤ joint n b c t r z := by
  have bd (x : Bool) : 0 ≤ frag n b c t (r x) true z.b0 z.b1 ∧
      frag n b c t (r x) true z.b0 z.b1 ≤ cell n b c t z.b0 z.b1 := by
    have h := fragSum n b c t (r x) z.b0 z.b1
    have h0 := fragNN (hv x) (ht x) false z.b0 z.b1
    exact ⟨fragNN (hv x) (ht x) true z.b0 z.b1, by omega⟩
  exact minNN (bd false) (bd true) z.a0 z.a1

def xRead (w : Assign → Int) (x a i j : Bool) :=
  if x then w ⟨false,a,i,j⟩ + w ⟨true,a,i,j⟩
  else w ⟨a,false,i,j⟩ + w ⟨a,true,i,j⟩

private theorem jointX (n b c t : Int) (r : Bool → Row) (x a i j : Bool) :
    xRead (joint n b c t r) x a i j = frag n b c t (r x) a i j := by
  have h0 := fragSum n b c t (r false) i j
  have h1 := fragSum n b c t (r true) i j
  cases x <;> cases a <;> simp [xRead,joint,cell] at * <;> omega

def rows (w : Assign → Int) : List (Nat × Assign) :=
  allAssign.map fun z => ((w z).toNat,z)

private theorem margRead (w : Assign → Int) (hw : ∀ z, 0 ≤ w z) (j : Nat) :
    marg (rows w) j = yRead (xRead w (xb j) (ab j)) (yb j) (bb j) := by
  have castW (z : Assign) : ((w z).toNat : Int) = w z := by have := hw z; omega
  cases hx : xb j <;> cases hy : yb j <;> cases ha : ab j <;> cases hb : bb j <;>
    simp [rows,allAssign,marg,agree,alice,bob,hx,hy,ha,hb,xRead,yRead,castW] <;> omega

def witness (D : Nat) (p : Nat → Int) : List (Nat × Assign) :=
  let b := col p false
  let c := col p true
  rows (joint D b c (boundary D b c (line p)) (line p))

theorem witness_spec {D p} (T : Terms D p) (ok : Eight D p) :
    total (witness D p) = D ∧ ∀ j, j < 16 → p j = marg (witness D p) j := by
  let b := col p false
  let c := col p true
  let r := line p
  let t := boundary D b c r
  have v (x : Bool) : Valid D b c (r x) := valid T x
  have cr (x : Bool) : L D b c (r x) ≤ H b c (r (!x)) := by
    apply cross (v x) (v (!x))
    intro i j
    simpa only [orient, corrEq T] using ok x i j
  have ht (x : Bool) : L D b c (r x) ≤ t ∧ t ≤ H b c (r x) := by
    have aa := own (v false)
    have bb' := own (v true)
    have ab' : L D b c (r false) ≤ H b c (r true) := cr false
    have ba' : L D b c (r true) ≤ H b c (r false) := cr true
    dsimp only [t,boundary]
    cases x <;> constructor <;> omega
  have hw := jointNN v ht
  have cells (j : Nat) (hj : j < 16) : p j = marg (witness D p) j := by
    change p j = marg (rows (joint D b c t r)) j
    rw [margRead _ hw j]
    have hx : xRead (joint D b c t r) (xb j) (ab j) =
        frag D b c t (r (xb j)) (ab j) :=
      funext fun i => funext fun k => jointX D b c t r (xb j) (ab j) i k
    rw [hx, fragRead]
    have d := decoded T (xb j) (yb j) (ab j) (bb j)
    simp only [q,raw,keyBack j hj] at d
    cases hy : yb j <;> simpa [hy,b,c,r] using d
  have h : IsLocal (total (witness D p)) p := ⟨witness D p,rfl,cells⟩
  have h1 := local_context_total _ _ h 0 (by decide)
  have h2 := T.norm 0 (by decide)
  exact ⟨by omega, cells⟩

theorem fine {D p} (T : Terms D p) : IsLocal D p ↔ Eight D p :=
  ⟨necessary, fun ok => ⟨witness D p, witness_spec T ok⟩⟩

def blind (j : Nat) : Int :=
  if ((ab j != bb j) == ((!(xb j)) && yb j)) then 5 else 1
def signedBad (j : Nat) : Int :=
  if ab j then (if bb j then 3 else 1) else (if bb j then 1 else -1)
def signal (j : Nat) : Int :=
  sigTable (bit (xb j)) (bit (yb j)) (bit (ab j)) (bit (bb j))

example : orient blind false false false = 0 ∧ orient blind true false false = 32 := by
  decide
example : ¬ IsLocal 12 blind := by
  intro h
  have k := necessary h true false false
  have v : orient blind true false false = 32 := by decide
  omega
example : Eight 1 (fun _ => 0) ∧ ctxTotal (fun _ => 0) 0 = 0 := by
  unfold Eight; decide
example : Eight 4 signedBad ∧ signedBad 0 = -1 ∧ ctxTotal signedBad 0 = 4 := by
  unfold Eight; decide
example : Eight 1 signal ∧ checkNoSignalling 2 2 2 2 (raw signal) = false := by
  unfold Eight; decide

#print axioms witness_spec
#print axioms fine
end T07
```

## 5. Actual verification evidence

- **Paper proof — PROVED; STRUCTURAL RESULT.** The interval elimination, two slice constructions, marginal identities, and scale preservation above are the evidence for sufficiency. They do not rely on a solver answer. The real-valued result is on paper, not a Lean theorem over `Real`.
- **Exact arithmetic — CHECKED on paper.** The five displayed rows reproduce the \(D=5\) fixture. The standard and alternative scores for the \(D=12\) control are \(0\) and \(32\) in numerator units. The three malformed/signalling controls are checked only as displayed. No finite sweep was executed in this call.
- **Source inspection — CHECKED on the supplied excerpts.** The supplied root `AGENTS.md` was read. `CONTRIBUTING.md`, other instruction files, actual checkout, and full primary article text: **NOT_INSPECTED** in this call. No result depends on the local N3 branch.
- **Prior receipt, not fresh execution.** `experiments/gerunds_reunion_astra/FINAL_TEAM_REPORT.md` reports isolated Lean checks for G09 and `CrossCheck.cross_exclusion`. Excluding a particular table at arbitrary rational denominator does not establish sufficiency for every valid table.
- **Lean, Rust, shell commands, branch and mutation tests: NOT RUN.** No exit status, new checker hash, proof dependency output or kernel receipt was observed for the scratch text. Its elaboration and kernel acceptance are **NOT_PROVED** here. The finite `decide` goals in the text are proposed checks, not run results.
- No edits, pilot, delegated calls, repair calls, or repository actions. Spend, elapsed time and actual runtime configuration: unavailable.

## 6. Remaining interpretive obligation

A completion is one law whose restrictions match the records. It does not say that all four outcomes happened, that the law is unique, or that the parties participated in one felt whole. Conversely, the blind fixture fails even if a decoder reads *every* cell correctly. That failure concerns compatibility of delivered data, not loss through a particular report.

The reunion clocks play no part in the proof. If used for a **PHYSICAL BENCHMARK**, V retains 40 Julian years versus 2 planet-hours (\(R=175{,}320\)); H retains 40 hours versus 2 planet-hours (\(R=20\)). Two hours is the dwell. The two totals retain their travel contributions \(R(2\,\mathrm h)+T_M\) and \(2\,\mathrm h+T_P\); a stationary reception window \([t_1,t_2]\) reads the retarded emission interval \([\tau_M(t_1-\mathcal T),\tau_M(t_2-\mathcal T)]\). For the rational table a decoder needs the scale, cell order, sign codebook and integer numerators. No bandwidth or receiving-clock duration follows from the coupling; a channel bound would have to count information-bearing timing and other side channels.

Jeremy's **FIRST-PERSON ANCHOR** is naming or distinguishing *as it occurs*, including its particular manner of being present. On main route P, that manner has **CHOSEN, ASSUMED — PHENOMENAL STARTING TERM** status. On the serious alternative U, occurring distinction has priority in the **order of specification**, before a physical or phenomenal reading; a law relating those readings remains **CONJECTURE — BRIDGE CLAIM**. Route D would owe a derivation from terms without that experiential meaning. Presence, character, felt unity, participation and continuity are **NOT_DERIVABLE_UNDER_STATED_TERMS** from these marginal equations. A zero cell is not a presented absence, a missing receipt, or a proposed absence of experience. Jeremy's objection to AGI/ASI as undefined absolutes remains his stated position. Neither the commentary attributed to Claude Fable 5.2 nor the unattributed Track P proposal is evidence for this coupling.

**Stopping verdict:** constructive completion attained on paper; kernel gate open. **One bounded next action:** when a consumer needs this result and an isolated check is authorized, read the contribution instructions and check this single scratch file against the pinned modules, retaining exact text, hashes, build output, dependency output and the control results in one receipt. No new framework is needed.

**Executive handoff.** Reuse `IsLocal`, `NoSignalling` and the two-fragment boundary idea. For arbitrary biased singles, compute the interval for the \(B_0,B_1\) positive-positive mass from each Alice setting. Their cross-comparisons are exactly the eight CHSH bounds. A common endpoint gives both fragments; a binary coupling in each Bob fibre gives the sixteen nonnegative weights. No division is needed, so integer inputs stay at their stated scale. Retain the standard-score-zero counterexample and the normalization, negative-cell and signalling controls. The mathematics answers existence, not unique reconstruction, physical registration or presence. The outstanding formal task is one isolated kernel receipt for the supplied construction.