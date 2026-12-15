import Std

set_option autoImplicit false
-- Permit small coefficient powers while keeping the height-scale powers symbolic.
set_option exponentiation.threshold 256

/-!
Conditional gap for a rational reading.

We use the witness radius `10^(-6379 * 9^156)` from `research/quantitative-gap/proof.md`.
A `Reading` contains 126 rational probabilities and a rational Gram defect.
The theorem assumes zero Gram defect and the residual inequality. Connecting
these data to the real squared overlaps of four orthonormal bases remains open.

The open hypothesis is `ResidualLower`: `1 / 10^(12756 * 9^156) ≤ residual10`.
The geometric clock-extraction sentence is not a field and not a theorem. It
is stated only in `research/quantitative-gap/slice_C_stall.md`. Sun's Theorem 8.2 and
the identification of `10μ` as a root of the critical determinant are not
formalized. No lemma takes an atlas class or an evidence flag.
-/

namespace MUB.ConditionalGap

def N : Nat := 9 ^ 156
def pow10 (k : Nat) : Nat := 10 ^ k

theorem ten_pow_pos (n : Nat) : 0 < pow10 n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow10, Nat.pow_succ]
    exact (Nat.mul_pos_iff_of_pos_right (by decide : 0 < 10)).mpr ih

def eta : Rat := 1 / (pow10 (6379 * N) : Rat)

theorem eta_pos : 0 < eta := by
  have hden : 0 < (pow10 (6379 * N) : Rat) := by
    exact Rat.natCast_pos.mpr (ten_pow_pos _)
  rw [eta, Rat.div_def, Rat.one_mul]
  simpa using (Rat.inv_pos.mpr hden)

/-- `k < 108` runs through pairs `(0,1)`, `(0,2)`, `(1,2)` in blocks of 36.
`k ≥ 108` runs through `(r, 3, i, 0)`. -/
def decode126 (k : Fin 126) : Nat × Nat × Nat × Nat :=
  if k.val < 108 then
    let pair := k.val / 36
    let rem := k.val % 36
    let r := if pair = 2 then 1 else 0
    let s := if pair = 0 then 1 else 2
    (r, s, rem / 6, rem % 6)
  else
    let t := k.val - 108
    (t / 6, 3, t % 6, 0)

def encode126 (r s i j : Nat) : Nat :=
  if s = 3 then 108 + r * 6 + i
  else if r = 0 then
    if s = 1 then i * 6 + j else 36 + i * 6 + j
  else 72 + i * 6 + j

theorem index_roundtrip (k : Fin 126) :
    let d := decode126 k
    encode126 d.1 d.2.1 d.2.2.1 d.2.2.2 = k.val ∧
      d.1 < d.2.1 ∧ d.2.1 ≤ 3 ∧ d.2.2.1 < 6 ∧ d.2.2.2 < 6 := by
  dsimp only [decode126]
  by_cases h108 : k.val < 108
  · rw [if_pos h108]
    dsimp only
    have hpair : k.val / 36 < 3 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 36)).mpr (by
        have hmul : 3 * 36 = 108 := by decide
        rw [← hmul] at h108
        exact h108)
    have hsplit : k.val / 36 * 36 + k.val % 36 = k.val :=
      Nat.div_add_mod' k.val 36
    have hrem : k.val % 36 < 36 := Nat.mod_lt _ (by decide : 0 < 36)
    have hi : (k.val % 36) / 6 < 6 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).mpr (by
        have hmul : 6 * 6 = 36 := by decide
        rw [← hmul] at hrem
        exact hrem)
    have hj : (k.val % 36) % 6 < 6 := Nat.mod_lt _ (by decide : 0 < 6)
    have hpack : (k.val % 36) / 6 * 6 + (k.val % 36) % 6 = k.val % 36 :=
      Nat.div_add_mod' (k.val % 36) 6
    have hthree : k.val / 36 = 0 ∨ k.val / 36 = 1 ∨ k.val / 36 = 2 := by omega
    rcases hthree with hp | hp | hp
    · simp only [encode126, hp]
      refine ⟨?_, by decide, by decide, hi, hj⟩
      rw [hpack]
      simpa [hp] using hsplit
    · have hs : (if (1 : Nat) = 0 then 1 else 2) = 2 := by decide
      have hr : (if (1 : Nat) = 2 then 1 else 0) = 0 := by decide
      simp only [encode126, hp, hs, hr]
      refine ⟨?_, by decide, by decide, hi, hj⟩
      rw [if_neg (by decide : (2 : Nat) ≠ 3), ite_true,
        if_neg (by decide : (2 : Nat) ≠ 1), Nat.add_assoc, hpack]
      have h36 : (1 : Nat) * 36 = 36 := by decide
      simpa [hp, h36] using hsplit
    · have hs : (if (2 : Nat) = 0 then 1 else 2) = 2 := by decide
      simp only [encode126, hp, hs]
      refine ⟨?_, by decide, by decide, hi, hj⟩
      rw [if_neg (by decide : (2 : Nat) ≠ 3), ite_true,
        if_neg (by decide : (1 : Nat) ≠ 0), Nat.add_assoc, hpack]
      have h72 : (2 : Nat) * 36 = 72 := by decide
      simpa [hp, h72] using hsplit
  · rw [if_neg h108]
    dsimp only
    have hle : 108 ≤ k.val := Nat.le_of_not_lt h108
    have ht : k.val - 108 < 18 := by omega
    have hi : (k.val - 108) / 6 < 3 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).mpr (by
        have hmul : 3 * 6 = 18 := by decide
        rw [← hmul] at ht
        exact ht)
    have hj : (k.val - 108) % 6 < 6 := Nat.mod_lt _ (by decide : 0 < 6)
    have hpack : (k.val - 108) / 6 * 6 + (k.val - 108) % 6 = k.val - 108 :=
      Nat.div_add_mod' (k.val - 108) 6
    have hback : 108 + (k.val - 108) = k.val := Nat.add_sub_of_le hle
    simp only [encode126, ite_true]
    refine ⟨?_, hi, by decide, hj, by decide⟩
    rw [Nat.add_assoc, hpack, hback]

-- Expression-tree degree and the submultiplicative coefficient majorant.

inductive Expr where
  | const : Int → Expr
  | var : Fin 156 → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

def exprDegree : Expr → Nat
  | .const _ => 0
  | .var _ => 1
  | .add a b => max (exprDegree a) (exprDegree b)
  | .mul a b => exprDegree a + exprDegree b

def majorant : Expr → Nat
  | .const z => z.natAbs
  | .var _ => 1
  | .add a b => majorant a + majorant b
  | .mul a b => majorant a * majorant b

def sumFin : (n : Nat) → (Fin n → Expr) → Expr
  | 0, _ => .const 0
  | n + 1, f => .add (sumFin n (fun i => f i.castSucc)) (f (Fin.last n))

/-- Right fold over `Fin n`. The expression fold and the star-ring fold stay
separate: one returns an `Expr` constructor and the other uses a ring operation. -/
def foldFin {α : Type} (zero : α) (op : α → α → α) : (n : Nat) → (Fin n → α) → α
  | 0, _ => zero
  | n + 1, f => op (foldFin zero op n (fun i => f i.castSucc)) (f (Fin.last n))

@[reducible] def finSum (n : Nat) (f : Fin n → Nat) : Nat :=
  foldFin 0 Nat.add n f

@[reducible] def finSumRat (n : Nat) (f : Fin n → Rat) : Rat :=
  foldFin 0 Rat.add n f

theorem majorant_sumFin (n : Nat) (f : Fin n → Expr) :
    majorant (sumFin n f) = finSum n (fun i => majorant (f i)) := by
  induction n with
  | zero => simp [sumFin, finSum, foldFin, majorant]
  | succ n ih =>
    unfold sumFin foldFin
    simp [majorant, ih, finSum]

theorem finSum_const (n c : Nat) (f : Fin n → Nat) (h : ∀ i, f i = c) :
    finSum n f = n * c := by
  induction n with
  | zero => simp [finSum, foldFin]
  | succ n ih =>
    have hrec := ih (fun i => f i.castSucc) (fun i => h _)
    simp only [finSum] at hrec
    have hlast := h (Fin.last n)
    calc
      finSum (n + 1) f = foldFin 0 Nat.add n (fun i => f i.castSucc) + f (Fin.last n) := by
        simp [finSum, foldFin]
      _ = n * c + c := by rw [hrec, hlast]
      _ = (n + 1) * c := (Nat.succ_mul n c).symm

theorem finSum_le (n c : Nat) (f : Fin n → Nat) (h : ∀ i, f i ≤ c) :
    finSum n f ≤ n * c := by
  induction n with
  | zero => simp [finSum, foldFin]
  | succ n ih =>
    simp only [finSum, foldFin]
    have htail := ih (fun i => f i.castSucc) (fun i => h _)
    have hlast := h (Fin.last n)
    have : foldFin 0 Nat.add n (fun i => f i.castSucc) + f (Fin.last n) ≤ n * c + c :=
      Nat.add_le_add htail hlast
    simpa [Nat.succ_mul] using this

theorem exprDegree_sumFin_le (n d : Nat) (f : Fin n → Expr)
    (h : ∀ i, exprDegree (f i) ≤ d) : exprDegree (sumFin n f) ≤ d := by
  induction n with
  | zero =>
    simp [sumFin, exprDegree]
  | succ n ih =>
    unfold sumFin
    simp [exprDegree]
    exact Nat.max_le.mpr ⟨ih (fun i => f i.castSucc) (fun i => h i.castSucc), h (Fin.last n)⟩

def sq (e : Expr) : Expr := .mul e e
def scaleInt (n : Int) (e : Expr) : Expr := .mul (.const n) e
def minusOne (e : Expr) : Expr := .add e (.const (-1))
def devSq (e : Expr) : Expr := sq (minusOne (scaleInt 6 e))
def bilin (i j : Fin 156) : Expr := .mul (.var i) (.var j)
def sbilin (i j : Fin 156) : Expr := .mul (.const (-1)) (bilin i j)

theorem majorant_sq (e : Expr) : majorant (sq e) = majorant e * majorant e := rfl

theorem majorant_pair (i j : Fin 156) :
    majorant (.add (sq (.var i)) (sq (.var j))) = 2 := by
  simp [sq, majorant]

theorem majorant_bilin (i j : Fin 156) : majorant (bilin i j) = 1 := by
  simp [bilin, majorant]

theorem majorant_sbilin (i j : Fin 156) : majorant (sbilin i j) = 1 := by
  simp [sbilin, bilin, majorant]

theorem exprDegree_sq (e : Expr) : exprDegree (sq e) = exprDegree e + exprDegree e := by
  simp [sq, exprDegree]

theorem exprDegree_pair (i j : Fin 156) :
    exprDegree (.add (sq (.var i)) (sq (.var j))) = 2 := by
  simp [sq, exprDegree]

theorem slotSucc_lt_72 (r c : Nat) (hr : r < 6) (hc : c < 6) :
    (r * 6 + c) * 2 + 1 < 72 := by
  have hr5 : r ≤ 5 := Nat.le_of_lt_succ hr
  have hc5 : c ≤ 5 := Nat.le_of_lt_succ hc
  have hle : (r * 6 + c) * 2 + 1 ≤ (5 * 6 + 5) * 2 + 1 :=
    Nat.add_le_add_right
      (Nat.mul_le_mul_right 2 (Nat.add_le_add (Nat.mul_le_mul_right 6 hr5) hc5)) 1
  exact Nat.lt_of_le_of_lt hle (by decide)

theorem aSlot_lt_156 (r c : Nat) (hr : r < 6) (hc : c < 6) :
    (r * 6 + c) * 2 < 156 :=
  Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self _) (slotSucc_lt_72 r c hr hc)) (by decide)

theorem bSlot_lt_156 (r c : Nat) (hr : r < 6) (hc : c < 6) :
    72 + (r * 6 + c) * 2 + 1 < 156 := by
  have hsum : 72 + ((r * 6 + c) * 2 + 1) < 144 := by
    simpa using Nat.add_lt_add_left (slotSucc_lt_72 r c hr hc) 72
  rw [← Nat.add_assoc] at hsum
  exact Nat.lt_trans hsum (by decide)

theorem vSlot_lt_156 (i : Nat) (hi : i < 6) : 144 + 2 * i + 1 < 156 := by
  have hi5 : i ≤ 5 := Nat.le_of_lt_succ hi
  have h2 : 2 * i ≤ 10 := by simpa using Nat.mul_le_mul_left 2 hi5
  have hsum : 144 + 2 * i ≤ 154 := by simpa using Nat.add_le_add_left h2 144
  have h1 : 144 + 2 * i + 1 ≤ 155 := by simpa using Nat.add_le_add_right hsum 1
  exact Nat.lt_of_le_of_lt h1 (by decide)

def aRe (r c : Fin 6) : Fin 156 :=
  ⟨(r.val * 6 + c.val) * 2, aSlot_lt_156 r.val c.val r.isLt c.isLt⟩

def aIm (r c : Fin 6) : Fin 156 :=
  ⟨(r.val * 6 + c.val) * 2 + 1,
    Nat.lt_trans (slotSucc_lt_72 r.val c.val r.isLt c.isLt) (by decide)⟩

def bRe (r c : Fin 6) : Fin 156 :=
  ⟨72 + (r.val * 6 + c.val) * 2,
    Nat.lt_trans (Nat.lt_succ_self _) (bSlot_lt_156 r.val c.val r.isLt c.isLt)⟩

def bIm (r c : Fin 6) : Fin 156 :=
  ⟨72 + (r.val * 6 + c.val) * 2 + 1, bSlot_lt_156 r.val c.val r.isLt c.isLt⟩

def vRe (i : Fin 6) : Fin 156 :=
  ⟨144 + 2 * i.val,
    Nat.lt_trans (Nat.lt_succ_self _) (vSlot_lt_156 i.val i.isLt)⟩

def vIm (i : Fin 6) : Fin 156 :=
  ⟨144 + 2 * i.val + 1, vSlot_lt_156 i.val i.isLt⟩

def coordProb (re im : Fin 156) : Expr :=
  .add (sq (.var re)) (sq (.var im))

def sixRe (u v p q : Fin 6 → Fin 156) : Expr :=
  sumFin 6 fun r => .add (bilin (u r) (v r)) (bilin (p r) (q r))

def sixIm (u v p q : Fin 6 → Fin 156) : Expr :=
  sumFin 6 fun r => .add (bilin (u r) (q r)) (sbilin (p r) (v r))

def sixProb (u v p q : Fin 6 → Fin 156) : Expr :=
  .add (sq (sixRe u v p q)) (sq (sixIm u v p q))

theorem majorant_abs_rows (re im : Fin 6 → Fin 156) :
    majorant (sumFin 6 fun r => .add (sq (.var (re r))) (sq (.var (im r)))) = 12 := by
  rw [majorant_sumFin]
  have h : ∀ r, majorant (.add (sq (.var (re r))) (sq (.var (im r)))) = 2 :=
    fun r => majorant_pair (re r) (im r)
  exact (finSum_const 6 2 _ h).trans (by decide)

theorem majorant_sixRe (u v p q : Fin 6 → Fin 156) :
    majorant (sixRe u v p q) = 12 := by
  rw [sixRe, majorant_sumFin]
  have h : ∀ r, majorant (.add (bilin (u r) (v r)) (bilin (p r) (q r))) = 2 := by
    intro r
    simp [majorant, majorant_bilin]
  exact (finSum_const 6 2 _ h).trans (by decide)

theorem majorant_sixIm (u v p q : Fin 6 → Fin 156) :
    majorant (sixIm u v p q) = 12 := by
  rw [sixIm, majorant_sumFin]
  have h : ∀ r, majorant (.add (bilin (u r) (q r)) (sbilin (p r) (v r))) = 2 := by
    intro r
    simp [majorant, majorant_bilin, majorant_sbilin]
  exact (finSum_const 6 2 _ h).trans (by decide)

theorem exprDegree_sixRe (u v p q : Fin 6 → Fin 156) :
    exprDegree (sixRe u v p q) ≤ 2 := by
  rw [sixRe]
  refine exprDegree_sumFin_le _ 2 _ ?_
  intro r
  simp [exprDegree, bilin]

theorem exprDegree_sixIm (u v p q : Fin 6 → Fin 156) :
    exprDegree (sixIm u v p q) ≤ 2 := by
  rw [sixIm]
  refine exprDegree_sumFin_le _ 2 _ ?_
  intro r
  simp [exprDegree, bilin, sbilin]

def diagEntry (re im : Fin 6 → Fin 6 → Fin 156) (i : Fin 6) : Expr :=
  .add (sq (minusOne (sumFin 6 fun r => .add (sq (.var (re r i))) (sq (.var (im r i))))))
    (sq (.const 0))

def offEntry (re im : Fin 6 → Fin 6 → Fin 156) (i j : Fin 6) : Expr :=
  .add
    (sq (sixRe (fun r => re r i) (fun r => re r j) (fun r => im r i) (fun r => im r j)))
    (sq (sixIm (fun r => re r i) (fun r => re r j) (fun r => im r i) (fun r => im r j)))

/-- Thirty ordered off-diagonal pairs. `j` skips `i`. -/
def offPair (t : Fin 30) : Fin 6 × Fin 6 :=
  let i := t.val / 5
  let r := t.val % 5
  let j := if r < i then r else r + 1
  have hi : i < 6 := by
    have ht : t.val < 6 * 5 := t.isLt
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 5)).mpr ht
  have hj : j < 6 := by
    have hr : r < 5 := Nat.mod_lt _ (by decide : 0 < 5)
    by_cases hri : r < i
    · simp [j, hri]
      exact Nat.lt_trans hr (by decide)
    · simp [j, hri]
      exact Nat.succ_lt_succ hr
  (⟨i, hi⟩, ⟨j, hj⟩)

def gramMatrix (re im : Fin 6 → Fin 6 → Fin 156) : Expr :=
  .add (sumFin 6 fun i => diagEntry re im i)
    (sumFin 30 fun t => offEntry re im (offPair t).1 (offPair t).2)

theorem majorant_diagEntry (re im : Fin 6 → Fin 6 → Fin 156) (i : Fin 6) :
    majorant (diagEntry re im i) = 169 := by
  unfold diagEntry
  have hacc := majorant_abs_rows (fun r => re r i) (fun r => im r i)
  simp only [majorant, majorant_sq, minusOne]
  rw [hacc]
  decide

theorem majorant_offEntry (re im : Fin 6 → Fin 6 → Fin 156) (i j : Fin 6) :
    majorant (offEntry re im i j) = 288 := by
  unfold offEntry
  have hre := majorant_sixRe (fun r => re r i) (fun r => re r j)
      (fun r => im r i) (fun r => im r j)
  have him := majorant_sixIm (fun r => re r i) (fun r => re r j)
      (fun r => im r i) (fun r => im r j)
  simp [majorant, sq, hre, him]

theorem exprDegree_diagEntry (re im : Fin 6 → Fin 6 → Fin 156) (i : Fin 6) :
    exprDegree (diagEntry re im i) ≤ 4 := by
  unfold diagEntry
  simp only [exprDegree, exprDegree_sq, minusOne]
  have hsum : exprDegree (sumFin 6 fun r => .add (sq (.var (re r i))) (sq (.var (im r i)))) ≤ 2 :=
    exprDegree_sumFin_le 6 2 _ fun r => Nat.le_of_eq (exprDegree_pair (re r i) (im r i))
  omega

theorem majorant_gram (re im : Fin 6 → Fin 6 → Fin 156) :
    majorant (gramMatrix re im) = 6 * 169 + 30 * 288 := by
  unfold gramMatrix
  rw [majorant, majorant_sumFin, majorant_sumFin]
  have hd : ∀ i, majorant (diagEntry re im i) = 169 := fun i => majorant_diagEntry re im i
  have ho : ∀ t : Fin 30, majorant (offEntry re im (offPair t).1 (offPair t).2) = 288 :=
    fun t => majorant_offEntry re im _ _
  rw [finSum_const (f := _) (h := hd), finSum_const (f := _) (h := ho)]

def looseFactor : Nat := 6 * 2 * 12 ^ 2 + 1
def looseSq : Nat := looseFactor ^ 2
def gramPaper : Nat := 72 * (13 ^ 2 + 12 ^ 2) + 13 ^ 2
def paperBound : Nat := gramPaper + 126 * looseSq

theorem paper_bound_value : paperBound = 376692271 := by decide
theorem paper_bound_lt_billion : paperBound < 10 ^ 9 := by decide

theorem structural_gram_le_paper :
    2 * (6 * 169 + 30 * 288) + 169 ≤ gramPaper := by
  decide

inductive OverlapKind where
  | coord (re im : Fin 156)
  | six (u v p q : Fin 6 → Fin 156)

def exprOfKind : OverlapKind → Expr
  | .coord re im => devSq (coordProb re im)
  | .six u v p q => devSq (sixProb u v p q)

def ijOf36 (k : Nat) : Fin 6 × Fin 6 :=
  have hmod : k % 36 < 36 := Nat.mod_lt k (by decide)
  have hi : (k % 36) / 6 < 6 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).mpr (by simpa using hmod)
  have hj : (k % 36) % 6 < 6 := Nat.mod_lt _ (by decide)
  (⟨(k % 36) / 6, hi⟩, ⟨(k % 36) % 6, hj⟩)

def overlapKind (k : Fin 126) : OverlapKind :=
  if h : k.val < 36 then
    let ij := ijOf36 k.val
    .coord (aRe ij.1 ij.2) (aIm ij.1 ij.2)
  else if h : k.val < 72 then
    let ij := ijOf36 k.val
    .coord (bRe ij.1 ij.2) (bIm ij.1 ij.2)
  else if h : k.val < 108 then
    let ij := ijOf36 k.val
    .six (fun r => aRe r ij.1) (fun r => bRe r ij.2)
      (fun r => aIm r ij.1) (fun r => bIm r ij.2)
  else if h : k.val < 114 then
    let i : Fin 6 := ⟨(k.val - 108) % 6, Nat.mod_lt _ (by decide)⟩
    .coord (vRe i) (vIm i)
  else if h : k.val < 120 then
    let i : Fin 6 := ⟨(k.val - 108) % 6, Nat.mod_lt _ (by decide)⟩
    .six (fun r => aRe r i) (fun r => vRe r) (fun r => aIm r i) (fun r => vIm r)
  else
    let i : Fin 6 := ⟨(k.val - 108) % 6, Nat.mod_lt _ (by decide)⟩
    .six (fun r => bRe r i) (fun r => vRe r) (fun r => bIm r i) (fun r => vIm r)

def overlapExpr (k : Fin 126) : Expr := exprOfKind (overlapKind k)

theorem majorant_coord_dev (re im : Fin 156) :
    majorant (devSq (coordProb re im)) = 169 := by
  simp [devSq, coordProb, minusOne, scaleInt, sq, majorant]

theorem majorant_six_dev (u v p q : Fin 6 → Fin 156) :
    majorant (devSq (sixProb u v p q)) = looseSq := by
  have hre := majorant_sixRe u v p q
  have him := majorant_sixIm u v p q
  simp [devSq, sixProb, minusOne, scaleInt, sq, majorant, hre, him, looseSq, looseFactor]

theorem majorant_kind_le (knd : OverlapKind) : majorant (exprOfKind knd) ≤ looseSq := by
  cases knd with
  | coord re im =>
    rw [exprOfKind, majorant_coord_dev]
    decide
  | six u v p q =>
    rw [exprOfKind, majorant_six_dev]
    exact Nat.le_refl _

theorem exprDegree_dev_of_le (e : Expr) (h : exprDegree e ≤ 4) :
    exprDegree (devSq e) ≤ 8 := by
  simp [devSq, minusOne, scaleInt, sq, exprDegree] at *
  omega

theorem exprDegree_kind_le (knd : OverlapKind) : exprDegree (exprOfKind knd) ≤ 8 := by
  cases knd with
  | coord re im =>
    apply exprDegree_dev_of_le
    simp [coordProb, sq, exprDegree]
  | six u v p q =>
    apply exprDegree_dev_of_le
    have hre := exprDegree_sixRe u v p q
    have him := exprDegree_sixIm u v p q
    simp [sixProb, sq, exprDegree]
    omega

def vecExpr : Expr :=
  sq (minusOne (sumFin 6 fun i => .add (sq (.var (vRe i))) (sq (.var (vIm i)))))

def residualExpr : Expr :=
  .add (.add (gramMatrix aRe aIm) (gramMatrix bRe bIm))
    (.add vecExpr (sumFin 126 overlapExpr))

theorem majorant_vec : majorant vecExpr = 169 := by
  have hacc := majorant_abs_rows vRe vIm
  simp only [vecExpr, majorant, majorant_sq, minusOne]
  rw [hacc]
  decide

theorem majorant_residual_le : majorant residualExpr ≤ paperBound := by
  have ha := majorant_gram aRe aIm
  have hb := majorant_gram bRe bIm
  have hv := majorant_vec
  have ho : majorant (sumFin 126 overlapExpr) ≤ 126 * looseSq := by
    rw [majorant_sumFin]
    exact finSum_le 126 looseSq _ fun k => majorant_kind_le (overlapKind k)
  have hpieces :
      majorant (gramMatrix aRe aIm) + majorant (gramMatrix bRe bIm) +
        (majorant vecExpr + majorant (sumFin 126 overlapExpr))
      ≤ (6 * 169 + 30 * 288) + (6 * 169 + 30 * 288) + (169 + 126 * looseSq) :=
    Nat.add_le_add (Nat.add_le_add (Nat.le_of_eq ha) (Nat.le_of_eq hb))
      (Nat.add_le_add (Nat.le_of_eq hv) ho)
  have hstruct : (6 * 169 + 30 * 288) + (6 * 169 + 30 * 288) + (169 + 126 * looseSq)
      ≤ paperBound := by
    have h := structural_gram_le_paper
    simp only [paperBound] at h ⊢
    omega
  rw [residualExpr, majorant, majorant, majorant]
  exact Nat.le_trans hpieces hstruct

theorem exprDegree_offEntry (re im : Fin 6 → Fin 6 → Fin 156) (i j : Fin 6) :
    exprDegree (offEntry re im i j) ≤ 4 := by
  have hre := exprDegree_sixRe (fun r => re r i) (fun r => re r j)
      (fun r => im r i) (fun r => im r j)
  have him := exprDegree_sixIm (fun r => re r i) (fun r => re r j)
      (fun r => im r i) (fun r => im r j)
  unfold offEntry
  simp only [exprDegree, sq]
  exact Nat.max_le.mpr ⟨by omega, by omega⟩

theorem exprDegree_vec : exprDegree vecExpr ≤ 4 := by
  unfold vecExpr
  rw [exprDegree_sq]
  have hinner :
      exprDegree (minusOne (sumFin 6 fun i => .add (sq (.var (vRe i))) (sq (.var (vIm i))))) ≤ 2 := by
    unfold minusOne
    simp only [exprDegree]
    refine Nat.max_le.mpr ⟨?_, ?_⟩
    · exact exprDegree_sumFin_le 6 2 _ fun i => Nat.le_of_eq (exprDegree_pair (vRe i) (vIm i))
    · decide
  exact Nat.le_trans (Nat.add_le_add hinner hinner) (by decide)

theorem exprDegree_gram (re im : Fin 6 → Fin 6 → Fin 156) :
    exprDegree (gramMatrix re im) ≤ 4 := by
  unfold gramMatrix
  simp only [exprDegree]
  refine Nat.max_le.mpr ⟨?_, ?_⟩
  · exact exprDegree_sumFin_le 6 4 _ fun i => exprDegree_diagEntry re im i
  · exact exprDegree_sumFin_le 30 4 _ fun t =>
      exprDegree_offEntry re im (offPair t).1 (offPair t).2

/-- Tree degree of `residualExpr`. Collecting terms cannot raise it. -/
theorem exprDegree_residual_le : exprDegree residualExpr ≤ 8 := by
  have hA : exprDegree (gramMatrix aRe aIm) ≤ 4 := exprDegree_gram aRe aIm
  have hB : exprDegree (gramMatrix bRe bIm) ≤ 4 := exprDegree_gram bRe bIm
  have hO : exprDegree (sumFin 126 overlapExpr) ≤ 8 :=
    exprDegree_sumFin_le 126 8 _ fun k => exprDegree_kind_le (overlapKind k)
  simp only [residualExpr, exprDegree]
  refine Nat.max_le.mpr ⟨?_, ?_⟩
  · exact Nat.le_trans (Nat.max_le.mpr ⟨hA, hB⟩) (by decide)
  · exact Nat.max_le.mpr ⟨Nat.le_trans exprDegree_vec (by decide), hO⟩

-- Distributed coefficient sum. Like terms, including distinct orders of the
-- same factors, are not all collected; collecting them cannot increase the sum.

abbrev Raw := List (Int × List Nat)

def termL1 : Raw → Nat
  | [] => 0
  | (c, _) :: rest => c.natAbs + termL1 rest

theorem termL1_append (p q : Raw) : termL1 (p ++ q) = termL1 p + termL1 q := by
  induction p with
  | nil => simp [termL1]
  | cons t rest ih =>
    cases t with
    | mk c m =>
      simp [termL1, ih, Nat.add_assoc]

def expandMul : Raw → Raw → Raw
  | [], _ => []
  | (c, m) :: rest, q =>
    (q.map fun u => (c * u.1, m ++ u.2)) ++ expandMul rest q

theorem map_scale_l1 (c : Int) (m : List Nat) (q : Raw) :
    termL1 (q.map fun u => (c * u.1, m ++ u.2)) = c.natAbs * termL1 q := by
  induction q with
  | nil => simp [termL1]
  | cons u us ih =>
    cases u with
    | mk cu mu =>
      simp [termL1, ih, Int.natAbs_mul, Nat.mul_add]

theorem expandMul_l1 (p q : Raw) : termL1 (expandMul p q) = termL1 p * termL1 q := by
  induction p with
  | nil => simp [expandMul, termL1]
  | cons t rest ih =>
    cases t with
    | mk c m =>
      simp [expandMul, termL1, termL1_append, map_scale_l1, ih, Nat.add_mul]

def expand : Expr → Raw
  | .const z => if z = 0 then [] else [(z, [])]
  | .var i => [(1, [i.val])]
  | .add a b => expand a ++ expand b
  | .mul a b => expandMul (expand a) (expand b)

theorem expand_l1 : ∀ e, termL1 (expand e) = majorant e
  | .const z => by
    by_cases hz : z = 0
    · simp [expand, hz, termL1, majorant]
    · simp [expand, hz, termL1, majorant]
  | .var i => by simp [expand, termL1, majorant]
  | .add a b => by
    simp [expand, termL1_append, majorant, expand_l1 a, expand_l1 b]
  | .mul a b => by
    simp [expand, expandMul_l1, majorant, expand_l1 a, expand_l1 b]

/-- Distributed coefficient sum of `residualExpr`, via `expand_l1` and the
majorant. Like terms are not collected. -/
theorem residual_coeffSum_le :
    termL1 (expand residualExpr) ≤ 376692271 :=
  Nat.le_trans (Nat.le_of_eq (expand_l1 residualExpr))
    (Nat.le_trans majorant_residual_le (Nat.le_of_eq paper_bound_value))

-- Univariate derivative of one integer polynomial. The multivariate face
-- equation and the replacement of a factor `x_i^9` are not proved here.

def uniAdd : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: uniAdd as bs

def uniScale (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: uniScale c as

def uniDerivAux : Nat → List Int → List Int
  | _, [] => []
  | k, c :: cs => (c * (k : Int)) :: uniDerivAux (k + 1) cs

def uniDeriv : List Int → List Int
  | [] => []
  | _ :: cs => uniDerivAux 1 cs

def mono (n : Nat) (c : Int) : List Int := List.replicate n 0 ++ [c]

def evalUni (x : Int) : List Int → Int
  | [] => 0
  | c :: cs => c + x * evalUni x cs

def l1Coeffs : List Int → Nat
  | [] => 0
  | c :: cs => c.natAbs + l1Coeffs cs

theorem uniDerivAux_add (k : Nat) (a b : List Int) :
    uniDerivAux k (uniAdd a b) = uniAdd (uniDerivAux k a) (uniDerivAux k b) := by
  induction a generalizing k b with
  | nil => simp [uniAdd, uniDerivAux]
  | cons x xs ih =>
    cases b with
    | nil => simp [uniAdd, uniDerivAux]
    | cons y ys => simp [uniAdd, uniDerivAux, ih, Int.add_mul]

theorem uniAdd_nil_right (a : List Int) : uniAdd a [] = a := by
  cases a <;> simp [uniAdd]

theorem uniDeriv_add (a b : List Int) :
    uniDeriv (uniAdd a b) = uniAdd (uniDeriv a) (uniDeriv b) := by
  cases a with
  | nil => simp [uniAdd, uniDeriv]
  | cons x xs =>
    cases b with
    | nil => simp [uniAdd, uniDeriv, uniAdd_nil_right]
    | cons y ys => simp [uniAdd, uniDeriv, uniDerivAux_add]

theorem uniDerivAux_scale (k : Nat) (c : Int) (p : List Int) :
    uniDerivAux k (uniScale c p) = uniScale c (uniDerivAux k p) := by
  induction p generalizing k with
  | nil => simp [uniScale, uniDerivAux]
  | cons x xs ih =>
    simp only [uniScale, uniDerivAux]
    rw [ih]
    congr 1
    rw [Int.mul_assoc]

theorem uniDeriv_scale (c : Int) (p : List Int) :
    uniDeriv (uniScale c p) = uniScale c (uniDeriv p) := by
  cases p with
  | nil => simp [uniDeriv, uniScale]
  | cons _ xs => simp [uniDeriv, uniScale, uniDerivAux_scale]

theorem uniScale_uniAdd (c : Int) (a b : List Int) :
    uniScale c (uniAdd a b) = uniAdd (uniScale c a) (uniScale c b) := by
  induction a generalizing b with
  | nil => simp [uniAdd, uniScale]
  | cons x xs ih =>
    cases b with
    | nil => simp [uniAdd, uniScale]
    | cons y ys => simp [uniAdd, uniScale, ih, Int.mul_add]

theorem uniScale_append (c : Int) (a b : List Int) :
    uniScale c (a ++ b) = uniScale c a ++ uniScale c b := by
  induction a with
  | nil => simp [uniScale]
  | cons _ xs ih => simp [uniScale, ih]

theorem uniScale_replicate_zero (c : Int) (n : Nat) :
    uniScale c (List.replicate n 0) = List.replicate n 0 := by
  induction n with
  | zero => simp [uniScale]
  | succ n ih => simp [List.replicate_succ, uniScale, ih]

theorem uniScale_mono (c a : Int) (n : Nat) :
    uniScale c (mono n a) = mono n (c * a) := by
  unfold mono
  rw [uniScale_append, uniScale_replicate_zero]
  simp [uniScale]

theorem uniDerivAux_shift (k m : Nat) (c : Int) :
    uniDerivAux k (List.replicate m 0 ++ [c]) =
      List.replicate m 0 ++ [c * ((k + m : Nat) : Int)] := by
  induction m generalizing k with
  | zero => simp [uniDerivAux]
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, uniDerivAux, ih]
    simp only [Int.zero_mul]
    rw [← List.cons_append]
    congr 1
    apply congrArg (fun n : Nat => [c * (n : Int)])
    omega

theorem uniDeriv_mono (n : Nat) (c : Int) (hn : 0 < n) :
    uniDeriv (mono n c) = mono (n - 1) (c * (n : Int)) := by
  cases n with
  | zero => cases hn
  | succ n =>
    have hsub : n + 1 - 1 = n := by omega
    unfold mono
    simp only [List.replicate_succ, List.cons_append, uniDeriv, hsub]
    rw [uniDerivAux_shift]
    congr 1
    apply congrArg (fun k : Nat => [c * (k : Int)])
    omega

/-- Coefficient identity: `deriv(10*f + t*x^10) = 10*(deriv f + t*x^9)`.
This is not a face restriction of `F` and it does not replace a factor `x_i^9`. -/
theorem cleared_critical (f : List Int) (t : Int) :
    uniDeriv (uniAdd (uniScale 10 f) (mono 10 t)) =
      uniScale 10 (uniAdd (uniDeriv f) (mono 9 t)) := by
  rw [uniDeriv_add, uniDeriv_scale]
  have hmono : uniDeriv (mono 10 t) = mono 9 (t * (10 : Int)) := by
    simpa using uniDeriv_mono 10 t (by decide)
  rw [hmono, uniScale_uniAdd, uniScale_mono, Int.mul_comm t (10 : Int)]

theorem initial_branch_degree (m : Nat) (hm : m ≤ 156) : 8 * m + 10 ≤ 1258 := by
  omega

/-- At a unit integer, Horner evaluation is at most the coefficient l1. -/
theorem evalUni_unit (s : Int) (p : List Int) (hs : s.natAbs = 1) :
    (evalUni s p).natAbs ≤ l1Coeffs p := by
  induction p with
  | nil => simp [evalUni, l1Coeffs]
  | cons c cs ih =>
    calc
      (c + s * evalUni s cs).natAbs
          ≤ c.natAbs + (s * evalUni s cs).natAbs := Int.natAbs_add_le _ _
      _ = c.natAbs + (evalUni s cs).natAbs := by
        rw [Int.natAbs_mul, hs, Nat.one_mul]
      _ ≤ c.natAbs + l1Coeffs cs := Nat.add_le_add_left ih _

-- Leibniz height. This is a coefficient-sum majorant, not a lower bound for `10μ`.

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_le_pow : ∀ n, fact n ≤ n ^ n
  | 0 => by decide
  | n + 1 => by
    calc
      fact (n + 1) = (n + 1) * fact n := rfl
      _ ≤ (n + 1) * n ^ n := Nat.mul_le_mul_left _ (fact_le_pow n)
      _ ≤ (n + 1) * (n + 1) ^ n :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) n)
      _ = (n + 1) ^ (n + 1) := by rw [← Nat.pow_succ']

theorem two_ten_pow_lt (k : Nat) : 2 * pow10 k < pow10 (k + 1) := by
  have h := Nat.mul_lt_mul_of_pos_right (by decide : 2 < 10) (ten_pow_pos k)
  have hform : pow10 (k + 1) = pow10 k * 10 := by
    simp [pow10, Nat.pow_succ]
  rw [Nat.mul_comm] at hform
  simpa [hform] using h

theorem pow10_pow (m n : Nat) : (pow10 m) ^ n = pow10 (m * n) := by
  unfold pow10
  rw [← Nat.pow_mul]

/-- Product of powers of ten. The exponents stay variables here so the kernel
does not reduce `Nat.pow_add` at `9^156`. -/
theorem pow10_mul_pow10 (m n : Nat) : pow10 m * pow10 n = pow10 (m + n) := by
  unfold pow10
  exact (Nat.pow_add 10 m n).symm

theorem pow10_le_pow10 {m n : Nat} (h : m ≤ n) : pow10 m ≤ pow10 n :=
  Nat.pow_le_pow_right (by decide : 0 < 10) h

theorem pow10_lt_pow10 {m n : Nat} (h : m < n) : pow10 m < pow10 n :=
  Nat.pow_lt_pow_right (by decide : 1 < 10) h

set_option exponentiation.threshold 13000 in
theorem entry_l1_lt :
    1 + (pow10 10 + 156) * (8 * pow10 9) ^ 1258 < pow10 12600 := by
  have hA : 8 * pow10 9 < pow10 10 := by decide
  have hpow : (8 * pow10 9) ^ 1258 < (pow10 10) ^ 1258 :=
    Nat.pow_lt_pow_left hA (by decide : (1258 : Nat) ≠ 0)
  have hC : pow10 10 + 156 < 2 * pow10 10 := by decide
  have hposC : 0 < pow10 10 + 156 := by decide
  have hstep1 :
      (pow10 10 + 156) * (8 * pow10 9) ^ 1258 <
        (pow10 10 + 156) * (pow10 10) ^ 1258 :=
    Nat.mul_lt_mul_of_pos_left hpow hposC
  have hposP : 0 < (pow10 10) ^ 1258 := by
    rw [pow10_pow]
    exact ten_pow_pos _
  have hstep2 :
      (pow10 10 + 156) * (pow10 10) ^ 1258 <
        (2 * pow10 10) * (pow10 10) ^ 1258 :=
    Nat.mul_lt_mul_of_pos_right hC hposP
  have hassoc : (2 * pow10 10) * (pow10 10) ^ 1258 =
      2 * (pow10 10 * (pow10 10) ^ 1258) := by
    rw [Nat.mul_assoc]
  have hsucc : pow10 10 * (pow10 10) ^ 1258 = (pow10 10) ^ 1259 := by
    rw [← Nat.pow_succ']
  have hpowmul : (pow10 10) ^ 1259 = pow10 (10 * 1259) := pow10_pow 10 1259
  have h12590 : 10 * 1259 = 12590 := by decide
  have htwo : 2 * pow10 12590 < pow10 12591 := two_ten_pow_lt 12590
  have hS : (pow10 10 + 156) * (8 * pow10 9) ^ 1258 < pow10 12591 := by
    have hlt := Nat.lt_trans hstep1 hstep2
    rw [hassoc, hsucc, hpowmul, h12590] at hlt
    exact Nat.lt_trans hlt htwo
  have hle : 1 + (pow10 10 + 156) * (8 * pow10 9) ^ 1258 ≤ pow10 12591 := by
    have hs := Nat.succ_le_of_lt hS
    simpa [Nat.add_comm] using hs
  have hcmp : pow10 12591 < pow10 12600 :=
    Nat.pow_lt_pow_right (by decide : 1 < 10) (by decide : 12591 < 12600)
  exact Nat.lt_of_le_of_lt hle hcmp

theorem nine_pow_lt_ten : N < pow10 156 := by
  have h : 9 ^ 156 < 10 ^ 156 :=
    Nat.pow_lt_pow_left (by decide : 9 < 10) (by decide : (156 : Nat) ≠ 0)
  exact h

theorem leibniz_height (q : Nat) (hq : q ≤ N) :
    fact q * (pow10 12600) ^ q ≤ pow10 (12756 * N) := by
  have hfact : fact q ≤ q ^ q := fact_le_pow q
  have hqN : q ^ q ≤ N ^ q := Nat.pow_le_pow_left hq q
  have hN : N ≤ pow10 156 := Nat.le_of_lt nine_pow_lt_ten
  have hNq : N ^ q ≤ (pow10 156) ^ q := Nat.pow_le_pow_left hN q
  have h156 : (pow10 156) ^ q = pow10 (156 * q) := pow10_pow 156 q
  have hfact10 : fact q ≤ pow10 (156 * q) :=
    Nat.le_trans hfact (Nat.le_trans hqN (Nat.le_trans hNq (Nat.le_of_eq h156)))
  have hC : (pow10 12600) ^ q = pow10 (12600 * q) := pow10_pow 12600 q
  have hmul : fact q * (pow10 12600) ^ q ≤ pow10 (156 * q) * pow10 (12600 * q) := by
    rw [hC]
    exact Nat.mul_le_mul_right _ hfact10
  have hexp : 156 * q + 12600 * q = 12756 * q := by
    have hsum : 156 + 12600 = 12756 := by decide
    have := Nat.add_mul 156 12600 q
    omega
  have hadd : pow10 (156 * q) * pow10 (12600 * q) = pow10 (12756 * q) := by
    rw [pow10_mul_pow10, hexp]
  have hlast : pow10 (12756 * q) ≤ pow10 (12756 * N) :=
    pow10_le_pow10 (Nat.mul_le_mul_left 12756 hq)
  rw [hadd] at hmul
  exact Nat.le_trans hmul hlast

-- Positive rational roots. Real roots are not in this type.

def evalRat (z : Rat) : List Int → Rat
  | [] => 0
  | c :: cs => (c : Rat) + z * evalRat z cs

theorem rat_abs_intCast (c : Int) : (c : Rat).abs = (c.natAbs : Rat) := by
  cases c with
  | ofNat n =>
    have hnat : (Int.ofNat n).natAbs = n := Int.natAbs_ofNat' n
    have hcoe : ((Int.ofNat n : Int) : Rat) = (n : Rat) := by
      rw [Int.ofNat_eq_natCast]
      exact Rat.intCast_natCast n
    rw [hnat, hcoe]
    exact Rat.abs_of_nonneg (by exact_mod_cast Nat.zero_le n)
  | negSucc n =>
    have hnat : (Int.negSucc n).natAbs = n + 1 := by
      rw [Int.natAbs_negSucc, Nat.succ_eq_add_one]
    have hcoe : ((Int.negSucc n : Int) : Rat) = -((n : Rat) + 1) := by
      rw [Int.negSucc_eq, Rat.intCast_neg, Rat.intCast_add, Rat.intCast_natCast,
        Rat.intCast_one]
    rw [hnat, hcoe, Rat.abs_neg]
    have hpos : 0 ≤ (n : Rat) + 1 :=
      Rat.add_nonneg (by exact_mod_cast Nat.zero_le n) (by decide)
    rw [Rat.abs_of_nonneg hpos]
    exact (Rat.natCast_add n 1).symm

theorem rat_abs_mul (a b : Rat) : (a * b).abs = a.abs * b.abs := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · rw [Rat.abs_of_nonneg ha, Rat.abs_of_nonneg hb,
        Rat.abs_of_nonneg (Rat.mul_nonneg ha hb)]
    · have hb' : b < 0 := Rat.not_le.mp hb
      have hb0 : b ≤ 0 := Rat.le_of_lt hb'
      rw [Rat.abs_of_nonneg ha, Rat.abs_of_nonpos hb0, Rat.mul_neg]
      have hnonpos : a * b ≤ 0 := by
        have h := Rat.mul_le_mul_of_nonneg_left hb0 ha
        simpa using h
      rw [Rat.abs_of_nonpos hnonpos]
  · have ha' : a < 0 := Rat.not_le.mp ha
    have ha0 : a ≤ 0 := Rat.le_of_lt ha'
    by_cases hb : 0 ≤ b
    · rw [Rat.abs_of_nonpos ha0, Rat.abs_of_nonneg hb, Rat.neg_mul]
      have hnonpos : a * b ≤ 0 := by
        have h := Rat.mul_le_mul_of_nonneg_right ha0 hb
        simpa using h
      rw [Rat.abs_of_nonpos hnonpos]
    · have hb' : b < 0 := Rat.not_le.mp hb
      have hb0 : b ≤ 0 := Rat.le_of_lt hb'
      rw [Rat.abs_of_nonpos ha0, Rat.abs_of_nonpos hb0]
      have hnonneg : 0 ≤ a * b := by
        -- (-a) ≥ 0, (-b) ≥ 0
        have ha1 : 0 ≤ -a := by
          have := (Rat.neg_le_neg_iff).mpr ha0
          simpa using this
        have hb1 : 0 ≤ -b := by
          have := (Rat.neg_le_neg_iff).mpr hb0
          simpa using this
        have h := Rat.mul_nonneg ha1 hb1
        simpa [Rat.neg_mul, Rat.mul_neg] using h
      rw [Rat.abs_of_nonneg hnonneg, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

theorem rat_add_nonpos {a b : Rat} (ha : a ≤ 0) (hb : b ≤ 0) : a + b ≤ 0 := by
  have h : a + b ≤ a + 0 := (Rat.add_le_add_left).mpr hb
  rw [Rat.add_zero] at h
  exact Rat.le_trans h ha

theorem rat_add_le_add {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans ((Rat.add_le_add_right).mpr hab) ((Rat.add_le_add_left).mpr hcd)

theorem rat_abs_add_le_of_nonneg_left (a b : Rat) (ha : 0 ≤ a) :
    (a + b).abs ≤ a.abs + b.abs := by
  rw [Rat.abs_of_nonneg ha]
  by_cases hb : 0 ≤ b
  · rw [Rat.abs_of_nonneg hb, Rat.abs_of_nonneg (Rat.add_nonneg ha hb)]
    exact Rat.le_refl
  · have hb0 : b ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hb)
    rw [Rat.abs_of_nonpos hb0]
    by_cases hab : 0 ≤ a + b
    · rw [Rat.abs_of_nonneg hab]
      have hbneg : b ≤ -b := by
        have h0 : 0 ≤ -b := by
          have := (Rat.neg_le_neg_iff).mpr hb0
          simpa using this
        exact Rat.le_trans hb0 h0
      exact (Rat.add_le_add_left).mpr hbneg
    · have hab0 : a + b ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hab)
      rw [Rat.abs_of_nonpos hab0, Rat.neg_add]
      have hna : -a ≤ a := by
        have hle : -a ≤ 0 := by
          have := (Rat.neg_le_neg_iff).mpr ha
          simpa using this
        exact Rat.le_trans hle ha
      exact (Rat.add_le_add_right).mpr hna

theorem rat_abs_add_le (a b : Rat) : (a + b).abs ≤ a.abs + b.abs := by
  by_cases ha : 0 ≤ a
  · exact rat_abs_add_le_of_nonneg_left a b ha
  · have ha0 : a ≤ 0 := Rat.le_of_lt (Rat.not_le.mp ha)
    by_cases hb : 0 ≤ b
    · have h := rat_abs_add_le_of_nonneg_left b a hb
      rw [Rat.add_comm b a, Rat.add_comm b.abs a.abs] at h
      exact h
    · have hb0 : b ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hb)
      rw [Rat.abs_of_nonpos ha0, Rat.abs_of_nonpos hb0,
        Rat.abs_of_nonpos (rat_add_nonpos ha0 hb0), Rat.neg_add]
      exact Rat.le_refl

theorem evalRat_abs_le (z : Rat) (p : List Int) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (evalRat z p).abs ≤ (l1Coeffs p : Rat) := by
  induction p with
  | nil => simp [evalRat, l1Coeffs, Rat.abs_zero]
  | cons c cs ih =>
    rw [evalRat, l1Coeffs, Rat.natCast_add]
    have htail : (z * evalRat z cs).abs ≤ (l1Coeffs cs : Rat) := by
      rw [rat_abs_mul, Rat.abs_of_nonneg hz0]
      have hstep : z * (evalRat z cs).abs ≤ z * (l1Coeffs cs : Rat) :=
        Rat.mul_le_mul_of_nonneg_left ih hz0
      have hunit : z * (l1Coeffs cs : Rat) ≤ (l1Coeffs cs : Rat) := by
        have hnonneg : 0 ≤ (l1Coeffs cs : Rat) := by exact_mod_cast Nat.zero_le _
        simpa using Rat.mul_le_mul_of_nonneg_right hz1 hnonneg
      exact Rat.le_trans hstep hunit
    exact Rat.le_trans (rat_abs_add_le _ _)
      (rat_add_le_add (by rw [rat_abs_intCast]; exact Rat.le_refl) htail)

theorem eq_neg_of_add_eq_zero {a b : Rat} (h : a + b = 0) : a = -b := by
  have h2 : a + b = -b + b := by
    rw [h, Rat.neg_add_cancel]
  exact Rat.add_right_cancel b h2

/-- A positive rational root of a univariate integer polynomial is at least the
reciprocal of a coefficient-sum bound. This hypothesis is not discharged for
`residualExpr`, and the theorem is not a lower bound for a real number `10μ`. -/
theorem positive_rat_root_lower (c : Int) (cs : List Int) (z : Rat) (B : Nat)
    (hroot : evalRat z (c :: cs) = 0) (hconst : 1 ≤ c.natAbs)
    (hB : l1Coeffs (c :: cs) ≤ B) (hz : 0 < z) :
    (1 : Rat) / (B : Rat) ≤ z := by
  have hBnat : 1 ≤ B := by
    have hc : 1 ≤ c.natAbs + l1Coeffs cs := Nat.le_trans hconst (Nat.le_add_right _ _)
    exact Nat.le_trans hc hB
  have hBrat : (1 : Rat) ≤ (B : Rat) := by exact_mod_cast hBnat
  by_cases hz1 : z ≤ 1
  · have hden : 0 < (B : Rat) := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide) hBnat)
    have hzero : (c : Rat) + z * evalRat z cs = 0 := by simpa [evalRat] using hroot
    have hcval : (c : Rat) = -(z * evalRat z cs) := by
      have h := hzero
      -- a + b = 0 → a = -b
      exact eq_neg_of_add_eq_zero h
    have habs : (c : Rat).abs = (z * evalRat z cs).abs := by
      rw [hcval, Rat.abs_neg]
    have hone : (1 : Rat) ≤ (c : Rat).abs := by
      rw [rat_abs_intCast]
      exact_mod_cast hconst
    have htail : (evalRat z cs).abs ≤ (l1Coeffs cs : Rat) :=
      evalRat_abs_le z cs (Rat.le_of_lt hz) hz1
    have hmul := rat_abs_mul z (evalRat z cs)
    have hzabs : z.abs = z := Rat.abs_of_nonneg (Rat.le_of_lt hz)
    have hle : (c : Rat).abs ≤ z * (l1Coeffs cs : Rat) := by
      rw [habs, hmul, hzabs]
      exact Rat.mul_le_mul_of_nonneg_left htail (Rat.le_of_lt hz)
    have hcs : (l1Coeffs cs : Rat) ≤ (B : Rat) := by
      have : l1Coeffs cs ≤ B := by
        have hall : c.natAbs + l1Coeffs cs ≤ B := hB
        exact Nat.le_trans (Nat.le_add_left _ _) hall
      exact_mod_cast this
    have hBz : (c : Rat).abs ≤ z * (B : Rat) :=
      Rat.le_trans hle (Rat.mul_le_mul_of_nonneg_left hcs (Rat.le_of_lt hz))
    have h1 : (1 : Rat) ≤ z * (B : Rat) := Rat.le_trans hone hBz
    have hinv : 0 ≤ ((B : Rat)⁻¹) := Rat.le_of_lt (Rat.inv_pos.mpr hden)
    have hmulinv := Rat.mul_le_mul_of_nonneg_right h1 hinv
    have hcancel : z * (B : Rat) * (B : Rat)⁻¹ = z := by
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hden), Rat.mul_one]
    have hleft : (1 : Rat) * (B : Rat)⁻¹ ≤ z := by
      simpa [hcancel] using hmulinv
    simpa [Rat.div_def, Rat.one_mul] using hleft
  · have hone_lt : (1 : Rat) < z := Rat.not_le.mp hz1
    have hden : 0 < (B : Rat) := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide) hBnat)
    have hinvpos : 0 < (B : Rat)⁻¹ := Rat.inv_pos.mpr hden
    have hinvle : (B : Rat)⁻¹ * 1 ≤ (B : Rat)⁻¹ * (B : Rat) :=
      Rat.mul_le_mul_of_nonneg_left hBrat (Rat.le_of_lt hinvpos)
    have hinv1 : (B : Rat)⁻¹ ≤ 1 := by
      simpa [Rat.mul_one, Rat.inv_mul_cancel _ (Rat.ne_of_gt hden)] using hinvle
    exact Rat.le_trans (by simpa [Rat.div_def, Rat.one_mul] using hinv1) (Rat.le_of_lt hone_lt)

-- Strictness. `181440 < 10^6` and `6 < 44*N` are sufficient for the comparison
-- with exponent `44*N`. They are not an equivalent form of that comparison.

theorem exponent_split : 2 * 6379 = 12758 ∧ 12758 = 12756 + 2 := by decide

theorem six_lt_two_N : 6 < 2 * N := by
  have h : 9 ^ 1 ≤ N := Nat.pow_le_pow_right (by decide) (by decide : 1 ≤ 156)
  omega

theorem margin_lt_shifted_pow : 181440 < pow10 (2 * N) := by
  have hsmall : 181440 < pow10 6 := by decide
  have hpow : pow10 6 < pow10 (2 * N) :=
    pow10_lt_pow10 six_lt_two_N
  exact Nat.lt_trans hsmall hpow

theorem eta_sq : eta * eta = 1 / (pow10 (12758 * N) : Rat) := by
  have hadd : 6379 * N + 6379 * N = 12758 * N :=
    (Nat.add_mul 6379 6379 N).symm.trans
      (congrArg (fun a => a * N) (by decide : 6379 + 6379 = 12758))
  have hprodNat : pow10 (6379 * N) * pow10 (6379 * N) = pow10 (12758 * N) :=
    (pow10_mul_pow10 (6379 * N) (6379 * N)).trans (congrArg pow10 hadd)
  have hprod : (pow10 (6379 * N) : Rat) * (pow10 (6379 * N) : Rat) =
      (pow10 (12758 * N) : Rat) :=
    (Rat.natCast_mul _ _).symm.trans (congrArg (fun n : Nat => (n : Rat)) hprodNat)
  rw [eta, Rat.div_def, Rat.one_mul, ← Rat.inv_mul_rev, Rat.mul_comm, hprod]
  exact ((Rat.div_def (1 : Rat) (pow10 (12758 * N) : Rat)).trans (Rat.one_mul _)).symm

/-- The rational comparison is exactly `181440 < 10^(2*N)`.
`181440 < 10^6` and `6 < 2*N` are a sufficient pair, not this equivalence. -/
theorem strictness_iff :
    (181440 : Rat) * eta * eta < 1 / (pow10 (12756 * N) : Rat) ↔
      181440 < pow10 (2 * N) := by
  rw [Rat.mul_assoc, eta_sq]
  have hApos : 0 < (pow10 (12758 * N) : Rat) := Rat.natCast_pos.mpr (ten_pow_pos _)
  have hBpos : 0 < (pow10 (12756 * N) : Rat) := Rat.natCast_pos.mpr (ten_pow_pos _)
  have hBne : (pow10 (12756 * N) : Rat) ≠ 0 := Rat.ne_of_gt hBpos
  have hsplit : (pow10 (12756 * N) : Rat) * (pow10 (2 * N) : Rat) =
      (pow10 (12758 * N) : Rat) :=
    (Rat.natCast_mul _ _).symm.trans (congrArg (fun n : Nat => (n : Rat))
      ((pow10_mul_pow10 (12756 * N) (2 * N)).trans (congrArg pow10
        ((Nat.add_mul 12756 2 N).symm.trans
          (congrArg (fun a => a * N) exponent_split.2.symm)))))
  have hdiv : (181440 : Rat) * (1 / (pow10 (12758 * N) : Rat)) =
      (181440 : Rat) / (pow10 (12758 * N) : Rat) := by
    rw [Rat.div_def, Rat.div_def, Rat.one_mul]
  rw [hdiv, Rat.div_lt_iff hApos]
  have hquot : (1 / (pow10 (12756 * N) : Rat)) * (pow10 (12758 * N) : Rat) =
      (pow10 (2 * N) : Rat) := by
    rw [← hsplit, Rat.div_def, Rat.one_mul, ← Rat.mul_assoc, Rat.inv_mul_cancel _ hBne, Rat.one_mul]
  rw [hquot]
  exact Rat.natCast_lt_natCast

theorem strictness_rat :
    (181440 : Rat) * eta * eta < 1 / (pow10 (12756 * N) : Rat) :=
  strictness_iff.mpr margin_lt_shifted_pow

-- Reading and the conditional conclusion.

def devSqSum (p : Fin 126 → Rat) : Rat :=
  finSumRat 126 fun k => (p k - 1 / 6) * (p k - 1 / 6)

structure Reading where
  prob : Fin 126 → Rat
  /-- Sum of the three non-probability terms of `F`. -/
  gramDefect : Rat

def Reading.residual10 (X : Reading) : Rat :=
  10 * X.gramDefect + 360 * devSqSum X.prob

/-- Lower bound on the rational residual `residual10`. -/
structure ResidualLower (X : Reading) : Prop where
  residual_lower : 1 / (pow10 (12756 * N) : Rat) ≤ X.residual10

theorem abs_le_iff {d cap : Rat} (hcap : 0 ≤ cap) :
    d.abs ≤ cap ↔ -cap ≤ d ∧ d ≤ cap := by
  constructor
  · intro h
    by_cases hd : 0 ≤ d
    · rw [Rat.abs_of_nonneg hd] at h
      refine ⟨?_, h⟩
      have hneg : -cap ≤ 0 := by
        have := (Rat.neg_le_neg_iff).mpr hcap
        simpa using this
      exact Rat.le_trans hneg hd
    · have hd0 : d ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hd)
      rw [Rat.abs_of_nonpos hd0] at h
      refine ⟨?_, Rat.le_trans hd0 hcap⟩
      have h' : -d ≤ -(-cap) := by simpa [Rat.neg_neg] using h
      exact (Rat.neg_le_neg_iff).mp h'
  · intro ⟨h1, h2⟩
    by_cases hd : 0 ≤ d
    · rw [Rat.abs_of_nonneg hd]
      exact h2
    · have hd0 : d ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hd)
      rw [Rat.abs_of_nonpos hd0]
      have h' : -d ≤ -(-cap) := (Rat.neg_le_neg_iff).mpr h1
      simpa [Rat.neg_neg] using h'

theorem sq_le_of_abs_le (d cap : Rat) (hcap : 0 ≤ cap) (h : d.abs ≤ cap) :
    d * d ≤ cap * cap := by
  have ⟨h1, h2⟩ := (abs_le_iff hcap).mp h
  have hleft : 0 ≤ cap - d := (Rat.le_iff_sub_nonneg d cap).mp h2
  have hright : 0 ≤ cap + d := by
    have hsub : 0 ≤ d - (-cap) := (Rat.le_iff_sub_nonneg (-cap) d).mp h1
    rw [Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm] at hsub
    exact hsub
  have hprod : 0 ≤ (cap - d) * (cap + d) := Rat.mul_nonneg hleft hright
  have hdiff : (cap - d) * (cap + d) = cap * cap - d * d := by
    calc
      (cap - d) * (cap + d)
          = (cap + -d) * (cap + d) := by rw [Rat.sub_eq_add_neg]
      _ = cap * (cap + d) + (-d) * (cap + d) := by rw [Rat.add_mul]
      _ = (cap * cap + cap * d) + ((-d) * cap + (-d) * d) := by
            rw [Rat.mul_add, Rat.mul_add]
      _ = (cap * cap + cap * d) + (-(d * cap) + -(d * d)) := by
            rw [Rat.neg_mul, Rat.neg_mul]
      _ = (cap * cap + cap * d) + (-(cap * d) + -(d * d)) := by
            rw [Rat.mul_comm d cap]
      _ = cap * cap + ((cap * d + -(cap * d)) + -(d * d)) := by
            rw [Rat.add_assoc, ← Rat.add_assoc (cap * d) (-(cap * d)) (-(d * d))]
      _ = cap * cap + (0 + -(d * d)) := by rw [Rat.add_neg_cancel]
      _ = cap * cap + -(d * d) := by rw [Rat.zero_add]
      _ = cap * cap - d * d := by rw [← Rat.sub_eq_add_neg]
  rw [hdiff] at hprod
  exact (Rat.le_iff_sub_nonneg (d * d) (cap * cap)).mpr hprod

theorem rat_mul_eval (a b c : Nat) (h : a * b = c) :
    (a : Rat) * (b : Rat) = (c : Rat) :=
  (Rat.natCast_mul a b).symm.trans (congrArg (fun n : Nat => (n : Rat)) h)

theorem rat_lt_of_le_of_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  have hac : a ≤ c := Rat.le_trans hab (Rat.le_of_lt hbc)
  have hnot : ¬ c ≤ a := by
    intro hca
    exact (Rat.lt_iff_le_and_not_ge.mp hbc).2 (Rat.le_trans hca hab)
  exact Rat.lt_iff_le_and_not_ge.mpr ⟨hac, hnot⟩

theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c :=
  rat_lt_of_le_of_lt (Rat.le_of_lt hab) hbc

/-- `(a*b)*(a*c) = (a*a)*(b*c)`, spelled out because `Rat.mul` is irreducible. -/
theorem rat_left_factor (a b c : Rat) : (a * b) * (a * c) = (a * a) * (b * c) := by
  calc
    (a * b) * (a * c) = a * (b * (a * c)) := Rat.mul_assoc a b (a * c)
    _ = a * ((b * a) * c) := by rw [← Rat.mul_assoc b a c]
    _ = a * ((a * b) * c) := by rw [Rat.mul_comm b a]
    _ = (a * (a * b)) * c := by rw [← Rat.mul_assoc a (a * b) c]
    _ = ((a * a) * b) * c := by rw [← Rat.mul_assoc a a b]
    _ = (a * a) * (b * c) := Rat.mul_assoc (a * a) b c

theorem finSumRat_le (n : Nat) (f : Fin n → Rat) (c : Rat) (h : ∀ i, f i ≤ c) :
    finSumRat n f ≤ (n : Rat) * c := by
  induction n with
  | zero => simp [finSumRat, foldFin]
  | succ n ih =>
    simp only [finSumRat, foldFin]
    have htail := ih (fun i => f i.castSucc) (fun i => h _)
    have hlast := h (Fin.last n)
    have hadd := rat_add_le_add htail hlast
    have hsplit : ((n + 1 : Nat) : Rat) * c = (n : Rat) * c + c := by
      have hone : ((1 : Nat) : Rat) = 1 := Rat.natCast_ofNat (a := 1)
      rw [Rat.natCast_add, Rat.add_mul, hone, Rat.one_mul]
    exact hsplit.symm ▸ hadd

theorem not_forall_fin {n : Nat} {P : Fin n → Prop} [DecidablePred P]
    (h : ¬ ∀ i, P i) : ∃ i, ¬ P i := by
  induction n with
  | zero =>
    exact False.elim (h fun i => i.elim0)
  | succ n ih =>
    by_cases hlast : P (Fin.last n)
    · have htail : ¬ ∀ i : Fin n, P i.castSucc := by
        intro hall
        apply h
        intro i
        induction i using Fin.lastCases with
        | last => exact hlast
        | cast j => exact hall j
      obtain ⟨i, hi⟩ := ih htail
      exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last n, hlast⟩

theorem exists_dev_gt_two_eta (X : Reading) (hOrth : X.gramDefect = 0)
    (hRes : ResidualLower X) :
    ∃ k : Fin 126, 2 * eta < (X.prob k - 1 / 6).abs := by
  have hnot : ¬ ∀ k, (X.prob k - 1 / 6).abs ≤ 2 * eta := by
    intro hall
    have hcap : 0 ≤ 2 * eta :=
      Rat.mul_nonneg (Rat.natCast_nonneg (a := 2)) (Rat.le_of_lt eta_pos)
    have hpt : ∀ k, (X.prob k - 1 / 6) * (X.prob k - 1 / 6) ≤ (2 * eta) * (2 * eta) :=
      fun k => sq_le_of_abs_le _ _ hcap (hall k)
    have hsum : devSqSum X.prob ≤ (126 : Rat) * ((2 * eta) * (2 * eta)) :=
      finSumRat_le _ _ _ hpt
    have hfour : (2 * eta) * (2 * eta) = 4 * (eta * eta) := by
      have h2 : (2 : Rat) * 2 = 4 := rat_mul_eval 2 2 4 (by decide)
      calc
        (2 * eta) * (2 * eta) = (2 * 2) * (eta * eta) := rat_left_factor 2 eta eta
        _ = 4 * (eta * eta) := by rw [h2]
    have hsum' : devSqSum X.prob ≤ 504 * (eta * eta) := by
      have h504 : (126 : Rat) * 4 = 504 := rat_mul_eval 126 4 504 (by decide)
      rw [hfour, ← Rat.mul_assoc, h504] at hsum
      exact hsum
    have hres : X.residual10 ≤ (181440 : Rat) * eta * eta := by
      unfold Reading.residual10
      rw [hOrth, Rat.mul_zero, Rat.zero_add]
      have h360 : (360 : Rat) * 504 = 181440 := rat_mul_eval 360 504 181440 (by decide)
      have hmul := Rat.mul_le_mul_of_nonneg_left hsum' (Rat.natCast_nonneg (a := 360))
      simp only [Rat.natCast_ofNat] at hmul
      rw [← Rat.mul_assoc, h360, ← Rat.mul_assoc] at hmul
      exact hmul
    have hlt : X.residual10 < 1 / (pow10 (12756 * N) : Rat) :=
      rat_lt_of_le_of_lt hres strictness_rat
    exact (Rat.not_le.mpr hlt) hRes.residual_lower
  have : DecidablePred fun k : Fin 126 => (X.prob k - 1 / 6).abs ≤ 2 * eta :=
    inferInstance
  obtain ⟨k, hk⟩ := not_forall_fin (P := fun k => (X.prob k - 1 / 6).abs ≤ 2 * eta) hnot
  exact ⟨k, Rat.not_le.mp hk⟩

theorem eta_lt_two_eta : eta < 2 * eta := by
  have h : (0 : Rat) < eta := eta_pos
  have hlt := (Rat.add_lt_add_left (c := eta)).mpr h
  have htwo : (2 : Rat) * eta = eta + eta := by
    have h2 : (2 : Rat) = 1 + 1 :=
      (congrArg (fun n : Nat => (n : Rat)) (by decide : (2 : Nat) = 1 + 1)).trans
        (Rat.natCast_add 1 1)
    rw [h2, Rat.add_mul, Rat.one_mul]
  simpa [htwo, Rat.add_zero] using hlt

/-- Some coordinate of a rational `Reading` deviates from `1/6` by more than `eta`.
The quantifier is `Reading`, not an orthonormal basis of `ℂ^6`. -/
theorem conditional_gap (X : Reading) (hOrth : X.gramDefect = 0)
    (hRes : ResidualLower X) :
    ∃ r s i j : Nat, r < s ∧ s ≤ 3 ∧ i < 6 ∧ j < 6 ∧
      ∃ h : encode126 r s i j < 126,
        eta < (X.prob ⟨encode126 r s i j, h⟩ - 1 / 6).abs := by
  obtain ⟨k, hk⟩ := exists_dev_gt_two_eta X hOrth hRes
  have hidx := index_roundtrip k
  let d := decode126 k
  have hbound : encode126 d.1 d.2.1 d.2.2.1 d.2.2.2 < 126 := by
    rw [show encode126 d.1 d.2.1 d.2.2.1 d.2.2.2 = k.val from hidx.1]
    exact k.isLt
  have hfin : (⟨encode126 d.1 d.2.1 d.2.2.1 d.2.2.2, hbound⟩ : Fin 126) = k := by
    apply Fin.ext
    exact hidx.1
  refine ⟨d.1, d.2.1, d.2.2.1, d.2.2.2, hidx.2.1, hidx.2.2.1, hidx.2.2.2.1,
    hidx.2.2.2.2, hbound, ?_⟩
  simpa [hfin] using rat_lt_trans eta_lt_two_eta hk

-- Eisenstein integers and the order-three Fourier bridge.

abbrev Eis := Int × Int

def eAdd (x y : Eis) : Eis := (x.1 + y.1, x.2 + y.2)
def eNeg (x : Eis) : Eis := (-x.1, -x.2)
def eMul (x y : Eis) : Eis :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
def eStar (x : Eis) : Eis := (x.1 - x.2, -x.2)

def omegaPow (n : Nat) : Eis :=
  match n % 3 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | _ => (-1, -1)

def fourierGram (i j : Fin 3) : Eis :=
  eAdd (eAdd
      (eMul (omegaPow (i.val * 0)) (eStar (omegaPow (j.val * 0))))
      (eMul (omegaPow (i.val * 1)) (eStar (omegaPow (j.val * 1)))))
    (eMul (omegaPow (i.val * 2)) (eStar (omegaPow (j.val * 2))))

theorem fin3_trichotomy (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
  | ⟨n + 3, h⟩ => omega

theorem fourier_gram (i j : Fin 3) :
    fourierGram i j = if i = j then (3, 0) else (0, 0) := by
  rcases fin3_trichotomy i with rfl | rfl | rfl
  all_goals rcases fin3_trichotomy j with rfl | rfl | rfl
  all_goals decide

def fourierApply (c : Fin 3 → Eis) (ℓ : Fin 3) : Eis :=
  eAdd (eAdd (eMul (omegaPow (0 * ℓ.val)) (c 0)) (eMul (omegaPow (1 * ℓ.val)) (c 1)))
    (eMul (omegaPow (2 * ℓ.val)) (c 2))

def fourierAdj (v : Fin 3 → Eis) (m : Fin 3) : Eis :=
  eAdd (eAdd (eMul (eStar (omegaPow (m.val * 0))) (v 0))
      (eMul (eStar (omegaPow (m.val * 1))) (v 1)))
    (eMul (eStar (omegaPow (m.val * 2))) (v 2))

theorem int_sub_of_sub (x y z : Int) : x - (y - z) = x - y + z := by
  calc
    x - (y - z) = x - (y + -z) := by rw [Int.sub_eq_add_neg (a := y) (b := z)]
    _ = x + -(y + -z) := by rw [Int.sub_eq_add_neg (a := x) (b := (y + -z))]
    _ = x + (-y + -(-z)) := by rw [Int.neg_add (a := y) (b := (-z))]
    _ = x + (-y + z) := by rw [Int.neg_neg z]
    _ = x + -y + z := by rw [← Int.add_assoc x (-y) z]
    _ = x - y + z := by rw [← Int.sub_eq_add_neg (a := x) (b := y)]

theorem int_sub_of_add (x y z : Int) : x - (y + z) = x - y - z := by
  calc
    x - (y + z) = x + -(y + z) := by rw [Int.sub_eq_add_neg (a := x) (b := (y + z))]
    _ = x + (-y + -z) := by rw [Int.neg_add (a := y) (b := z)]
    _ = x + -y + -z := by rw [← Int.add_assoc x (-y) (-z)]
    _ = x - y + -z := by rw [← Int.sub_eq_add_neg (a := x) (b := y)]
    _ = x - y - z := by rw [← Int.sub_eq_add_neg (a := (x - y)) (b := z)]

theorem eMul_add (x y z : Eis) : eMul x (eAdd y z) = eAdd (eMul x y) (eMul x z) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  rcases z with ⟨e, f⟩
  apply Prod.ext
  · simp only [eMul, eAdd]
    have hL : a * (c + e) - b * (d + f) =
        a * c + a * e + -(b * d) + -(b * f) := by
      rw [Int.mul_add a c e, Int.mul_add b d f,
        int_sub_of_add (a * c + a * e) (b * d) (b * f),
        Int.sub_eq_add_neg (a := (a * c + a * e)) (b := (b * d)),
        Int.sub_eq_add_neg (a := (a * c + a * e + -(b * d))) (b := (b * f))]
    have hR : (a * c - b * d) + (a * e - b * f) =
        a * c + -(b * d) + (a * e + -(b * f)) := by
      rw [Int.sub_eq_add_neg (a := (a * c)) (b := (b * d)), Int.sub_eq_add_neg (a := (a * e)) (b := (b * f))]
    rw [hL, hR]
    ac_rfl
  · simp only [eMul, eAdd]
    have hL : a * (d + f) + b * (c + e) - b * (d + f) =
        a * d + a * f + (b * c + b * e) + (-(b * d) + -(b * f)) := by
      rw [Int.mul_add a d f, Int.mul_add b c e, Int.mul_add b d f,
        Int.sub_eq_add_neg (a := ((a * d + a * f) + (b * c + b * e))) (b := (b * d + b * f)),
        Int.neg_add (a := (b * d)) (b := (b * f))]
    have hR : (a * d + b * c - b * d) + (a * f + b * e - b * f) =
        (a * d + b * c + -(b * d)) + (a * f + b * e + -(b * f)) := by
      rw [Int.sub_eq_add_neg (a := (a * d + b * c)) (b := (b * d)),
        Int.sub_eq_add_neg (a := (a * f + b * e)) (b := (b * f))]
    rw [hL, hR]
    ac_rfl

theorem eAdd_zero_left (x : Eis) : eAdd (0, 0) x = x := by
  cases x
  simp [eAdd]

theorem eMul_zero (x : Eis) : eMul (0, 0) x = (0, 0) := by
  cases x
  simp [eMul]

theorem eMul_three (x : Eis) : eMul (3, 0) x = (3 * x.1, 3 * x.2) := by
  cases x
  simp [eMul]

theorem three_mul_zero (a b : Int) (h : (3 * a, 3 * b) = ((0, 0) : Eis)) :
    (a, b) = (0, 0) := by
  have h1 : 3 * a = 0 := congrArg Prod.fst h
  have h2 : 3 * b = 0 := congrArg Prod.snd h
  have ha : a = 0 := by
    have := (Int.mul_eq_zero.mp h1)
    cases this with
    | inl h3 => exact absurd h3 (by decide)
    | inr ha => exact ha
  have hb : b = 0 := by
    have := (Int.mul_eq_zero.mp h2)
    cases this with
    | inl h3 => exact absurd h3 (by decide)
    | inr hb => exact hb
  simp [ha, hb]

theorem sum_zero_opposite (x y : Eis) (h : eAdd x y = (0, 0)) : y = eNeg x := by
  cases x with
  | mk a b =>
    cases y with
    | mk c d =>
      have hpair : (a + c, b + d) = (0, 0) := by simpa only [eAdd] using h
      have h1 : a + c = 0 := congrArg Prod.fst hpair
      have h2 : b + d = 0 := congrArg Prod.snd hpair
      have hc : c = -a := (Int.neg_eq_of_add_eq_zero h1).symm
      have hd : d = -b := (Int.neg_eq_of_add_eq_zero h2).symm
      simp [eNeg, hc, hd]

def eSum3 (f : Fin 3 → Eis) : Eis :=
  eAdd (eAdd (f 0) (f 1)) (f 2)

theorem eAdd_zero_right (x : Eis) : eAdd x (0, 0) = x := by
  cases x
  simp [eAdd]

theorem eMul_comm (x y : Eis) : eMul x y = eMul y x := by
  cases x; cases y
  simp [eMul, Int.mul_comm, Int.add_comm]

theorem eMul_zero_right (x : Eis) : eMul x (0, 0) = (0, 0) := by
  rw [eMul_comm, eMul_zero]

theorem eMul_assoc (x y z : Eis) : eMul (eMul x y) z = eMul x (eMul y z) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  rcases z with ⟨e, f⟩
  apply Prod.ext
  · simp only [eMul]
    have hLp : (a * c - b * d) * e = a * c * e - b * d * e := by
      rw [Int.sub_mul (a * c) (b * d) e]
    have hLq : (a * d + b * c - b * d) * f = (a * d + b * c) * f - b * d * f := by
      rw [Int.sub_mul (a * d + b * c) (b * d) f]
    have hLq2 : (a * d + b * c) * f = a * d * f + b * c * f := by
      rw [Int.add_mul (a * d) (b * c) f]
    have hL : (a * c - b * d) * e - (a * d + b * c - b * d) * f =
        a * c * e - b * d * e - (a * d * f + b * c * f) + b * d * f := by
      rw [hLp, hLq, hLq2,
        int_sub_of_sub (a * c * e - b * d * e) (a * d * f + b * c * f) (b * d * f)]
    have hLflat : a * c * e - b * d * e - (a * d * f + b * c * f) + b * d * f =
        a * c * e - b * d * e - a * d * f - b * c * f + b * d * f := by
      rw [int_sub_of_add (a * c * e - b * d * e) (a * d * f) (b * c * f)]
    have hLsum : a * c * e - b * d * e - a * d * f - b * c * f + b * d * f =
        a * c * e + -(b * d * e) + -(a * d * f) + -(b * c * f) + b * d * f := by
      rw [Int.sub_eq_add_neg (a := (a * c * e)) (b := (b * d * e)),
        Int.sub_eq_add_neg (a := (a * c * e + -(b * d * e))) (b := (a * d * f)),
        Int.sub_eq_add_neg (a := (a * c * e + -(b * d * e) + -(a * d * f))) (b := (b * c * f))]
    have hRa : a * (c * e - d * f) = a * (c * e) - a * (d * f) :=
      Int.mul_sub a (c * e) (d * f)
    have hRb : b * (c * f + d * e - d * f) = b * (c * f + d * e) - b * (d * f) :=
      Int.mul_sub b (c * f + d * e) (d * f)
    have hR : a * (c * e - d * f) - b * (c * f + d * e - d * f) =
        a * c * e + -(a * d * f) + -(b * c * f) + -(b * d * e) + b * d * f := by
      rw [hRa, (Int.mul_assoc a c e).symm, (Int.mul_assoc a d f).symm, hRb,
        Int.mul_add b (c * f) (d * e), (Int.mul_assoc b c f).symm,
        (Int.mul_assoc b d e).symm, (Int.mul_assoc b d f).symm,
        int_sub_of_sub (a * c * e - a * d * f) (b * c * f + b * d * e) (b * d * f),
        int_sub_of_add (a * c * e - a * d * f) (b * c * f) (b * d * e),
        Int.sub_eq_add_neg (a := (a * c * e)) (b := (a * d * f)),
        Int.sub_eq_add_neg (a := (a * c * e + -(a * d * f))) (b := (b * c * f)),
        Int.sub_eq_add_neg (a := (a * c * e + -(a * d * f) + -(b * c * f))) (b := (b * d * e))]
    rw [hL, hLflat, hLsum, hR]
    ac_rfl
  · simp only [eMul]
    have hPf : (a * c - b * d) * f = a * c * f - b * d * f := by
      rw [Int.sub_mul (a * c) (b * d) f]
    have hQe : (a * d + b * c - b * d) * e =
        a * d * e + b * c * e - b * d * e := by
      rw [Int.sub_mul (a * d + b * c) (b * d) e, Int.add_mul (a * d) (b * c) e]
    have hQf : (a * d + b * c - b * d) * f =
        a * d * f + b * c * f - b * d * f := by
      rw [Int.sub_mul (a * d + b * c) (b * d) f, Int.add_mul (a * d) (b * c) f]
    have hL : (a * c - b * d) * f + (a * d + b * c - b * d) * e -
          (a * d + b * c - b * d) * f =
        a * c * f + -(b * d * f) + (a * d * e + b * c * e) + -(b * d * e) +
          -(a * d * f) + -(b * c * f) + b * d * f := by
      rw [hPf, hQe, hQf,
        Int.sub_eq_add_neg (a := (a * c * f)) (b := (b * d * f)),
        Int.sub_eq_add_neg (a := (a * d * e + b * c * e)) (b := (b * d * e)),
        Int.sub_eq_add_neg (a := (a * d * f + b * c * f)) (b := (b * d * f)),
        Int.sub_eq_add_neg
          (a := ((a * c * f + -(b * d * f)) + ((a * d * e + b * c * e) + -(b * d * e))))
          (b := ((a * d * f + b * c * f) + -(b * d * f))),
        Int.neg_add (a := (a * d * f + b * c * f)) (b := (-(b * d * f))),
        Int.neg_add (a := (a * d * f)) (b := (b * c * f)), Int.neg_neg (b * d * f)]
      ac_rfl
    have hAs : a * (c * f + d * e - d * f) = a * c * f + a * d * e - a * d * f := by
      rw [Int.mul_sub a (c * f + d * e) (d * f), Int.mul_add a (c * f) (d * e),
        (Int.mul_assoc a c f).symm, (Int.mul_assoc a d e).symm,
        (Int.mul_assoc a d f).symm]
    have hBr : b * (c * e - d * f) = b * c * e - b * d * f := by
      rw [Int.mul_sub b (c * e) (d * f), (Int.mul_assoc b c e).symm,
        (Int.mul_assoc b d f).symm]
    have hBs : b * (c * f + d * e - d * f) = b * c * f + b * d * e - b * d * f := by
      rw [Int.mul_sub b (c * f + d * e) (d * f), Int.mul_add b (c * f) (d * e),
        (Int.mul_assoc b c f).symm, (Int.mul_assoc b d e).symm,
        (Int.mul_assoc b d f).symm]
    have hR : a * (c * f + d * e - d * f) + b * (c * e - d * f) -
          b * (c * f + d * e - d * f) =
        a * c * f + a * d * e + -(a * d * f) + (b * c * e + -(b * d * f)) +
          -(b * c * f) + -(b * d * e) + b * d * f := by
      rw [hAs, hBr, hBs,
        Int.sub_eq_add_neg (a := (a * c * f + a * d * e)) (b := (a * d * f)),
        Int.sub_eq_add_neg (a := (b * c * e)) (b := (b * d * f)),
        Int.sub_eq_add_neg (a := (b * c * f + b * d * e)) (b := (b * d * f)),
        Int.sub_eq_add_neg
          (a := ((a * c * f + a * d * e + -(a * d * f)) + (b * c * e + -(b * d * f))))
          (b := ((b * c * f + b * d * e) + -(b * d * f))),
        Int.neg_add (a := (b * c * f + b * d * e)) (b := (-(b * d * f))),
        Int.neg_add (a := (b * c * f)) (b := (b * d * e)), Int.neg_neg (b * d * f)]
      ac_rfl
    rw [hL, hR]
    ac_rfl

theorem eMul_eSum3 (x : Eis) (f : Fin 3 → Eis) :
    eMul x (eSum3 f) = eSum3 (fun i => eMul x (f i)) := by
  simp only [eSum3]
  rw [eMul_add x (eAdd (f 0) (f 1)) (f 2), eMul_add x (f 0) (f 1)]

theorem eSum3_mul (f : Fin 3 → Eis) (x : Eis) :
    eSum3 (fun i => eMul (f i) x) = eMul (eSum3 f) x := by
  simp only [eSum3]
  rw [eMul_comm (f 0) x, eMul_comm (f 1) x, eMul_comm (f 2) x]
  rw [← eMul_add x (f 0) (f 1), ← eMul_add x (eAdd (f 0) (f 1)) (f 2)]
  rw [eMul_comm x (eAdd (eAdd (f 0) (f 1)) (f 2))]

theorem fourierApply_sum (c : Fin 3 → Eis) (ℓ : Fin 3) :
    fourierApply c ℓ = eSum3 (fun j => eMul (omegaPow (j.val * ℓ.val)) (c j)) := by
  simp [fourierApply, eSum3]

theorem fourierAdj_sum (v : Fin 3 → Eis) (m : Fin 3) :
    fourierAdj v m = eSum3 (fun ℓ => eMul (eStar (omegaPow (m.val * ℓ.val))) (v ℓ)) := by
  simp [fourierAdj, eSum3]

theorem fourierGram_sum (i j : Fin 3) :
    fourierGram i j =
      eSum3 (fun ℓ => eMul (omegaPow (i.val * ℓ.val)) (eStar (omegaPow (j.val * ℓ.val)))) := by
  simp [fourierGram, eSum3]

theorem eSum3_swap (f : Fin 3 → Fin 3 → Eis) :
    eSum3 (fun i => eSum3 (fun j => f i j)) =
      eSum3 (fun j => eSum3 (fun i => f i j)) := by
  apply Prod.ext
  · dsimp only [eSum3, eAdd]
    ac_rfl
  · dsimp only [eSum3, eAdd]
    ac_rfl

theorem fourier_recon (c : Fin 3 → Eis) (m : Fin 3) :
    fourierAdj (fourierApply c) m = eMul (3, 0) (c m) := by
  rw [fourierAdj_sum]
  simp only [fourierApply_sum]
  have hpull : eSum3 (fun ℓ =>
      eMul (eStar (omegaPow (m.val * ℓ.val)))
        (eSum3 (fun j => eMul (omegaPow (j.val * ℓ.val)) (c j)))) =
      eSum3 (fun ℓ => eSum3 (fun j =>
        eMul (eMul (eStar (omegaPow (m.val * ℓ.val))) (omegaPow (j.val * ℓ.val))) (c j))) := by
    apply congrArg eSum3
    funext ℓ
    rw [eMul_eSum3]
    apply congrArg eSum3
    funext j
    rw [eMul_assoc]
  rw [hpull, eSum3_swap]
  have hcoeff : eSum3 (fun j => eSum3 (fun ℓ =>
      eMul (eMul (eStar (omegaPow (m.val * ℓ.val))) (omegaPow (j.val * ℓ.val))) (c j))) =
      eSum3 (fun j => eMul (fourierGram j m) (c j)) := by
    apply congrArg eSum3
    funext j
    have hswap : eSum3 (fun ℓ =>
        eMul (eMul (eStar (omegaPow (m.val * ℓ.val))) (omegaPow (j.val * ℓ.val))) (c j)) =
        eSum3 (fun ℓ =>
          eMul (eMul (omegaPow (j.val * ℓ.val)) (eStar (omegaPow (m.val * ℓ.val)))) (c j)) := by
      apply congrArg eSum3
      funext ℓ
      rw [eMul_comm (eStar _) (omegaPow _)]
    rw [hswap, eSum3_mul, ← fourierGram_sum]
  rw [hcoeff]
  rcases fin3_trichotomy m with rfl | rfl | rfl
  · simp [eSum3, fourier_gram, eMul_zero, eAdd_zero_right]
  · simp [eSum3, fourier_gram, eMul_zero, eAdd_zero_left, eAdd_zero_right]
  · simp [eSum3, fourier_gram, eMul_zero, eAdd_zero_left, eAdd_zero_right]

theorem fourier_kernel (c : Fin 3 → Eis) (h : ∀ ℓ, fourierApply c ℓ = (0, 0))
    (m : Fin 3) : c m = (0, 0) := by
  have hz : fourierAdj (fourierApply c) m = (0, 0) := by
    rw [fourierAdj]
    simp only [h, eMul_zero_right, eAdd_zero_left]
  rw [fourier_recon] at hz
  rw [eMul_three] at hz
  exact three_mul_zero _ _ hz

/-- Bridge step: a vanishing three-point Fourier sum forces `d₁ = -d₀` at every index. -/
theorem fourier_column_opposite (d0 d1 : Fin 3 → Eis)
    (h : ∀ ℓ, fourierApply (fun j => eAdd (d0 j) (d1 j)) ℓ = (0, 0)) (j : Fin 3) :
    d1 j = eNeg (d0 j) :=
  sum_zero_opposite (d0 j) (d1 j) (fourier_kernel _ h j)

-- K_ξ numerators as Laurent monomials in three phases.

structure LTerm where
  e0 : Int
  e1 : Int
  e2 : Int
  coeff : Eis
  deriving DecidableEq

def lAdd (xs : List LTerm) (t : LTerm) : List LTerm :=
  match xs with
  | [] => if t.coeff = (0, 0) then [] else [t]
  | u :: us =>
    if t.e0 = u.e0 ∧ t.e1 = u.e1 ∧ t.e2 = u.e2 then
      let c := eAdd t.coeff u.coeff
      if c = (0, 0) then us else {u with coeff := c} :: us
    else u :: lAdd us t

def lSum : List LTerm → List LTerm
  | [] => []
  | t :: ts => lAdd (lSum ts) t

def kCoeff (j l a b : Nat) : Eis :=
  eMul (omegaPow (j * l)) (if a * b % 2 = 0 then (1, 0) else (-1, 0))

def kExp (j b : Nat) : Int × Int × Int :=
  match j with
  | 0 => (-(b : Int), 0, 0)
  | 1 => (0, -(b : Int), 0)
  | _ => (0, 0, -(b : Int))

def kTerm (j a l b : Nat) : LTerm :=
  let e := kExp j b
  { e0 := e.1, e1 := e.2.1, e2 := e.2.2, coeff := kCoeff j l a b }

def lStar (t : LTerm) : LTerm :=
  { e0 := -t.e0, e1 := -t.e1, e2 := -t.e2, coeff := eStar t.coeff }

def lMul (x y : LTerm) : LTerm :=
  { e0 := x.e0 + y.e0, e1 := x.e1 + y.e1, e2 := x.e2 + y.e2,
    coeff := eMul x.coeff y.coeff }

def colPair (c1 c2 : Fin 6) : List LTerm :=
  let l1 := c1.val / 2
  let b1 := c1.val % 2
  let l2 := c2.val / 2
  let b2 := c2.val % 2
  lSum <|
    (List.ofFn fun j : Fin 3 =>
      lMul (lStar (kTerm j.val 0 l1 b1)) (kTerm j.val 0 l2 b2))
    ++
    (List.ofFn fun j : Fin 3 =>
      lMul (lStar (kTerm j.val 1 l1 b1)) (kTerm j.val 1 l2 b2))

def expectedCol (c1 c2 : Fin 6) : List LTerm :=
  if c1 = c2 then [{ e0 := 0, e1 := 0, e2 := 0, coeff := (6, 0) }] else []

theorem fin6_cases (i : Fin 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
  | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | ⟨4, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | ⟨5, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | ⟨n + 6, h⟩ => omega

theorem k_column_gram (c1 c2 : Fin 6) : colPair c1 c2 = expectedCol c1 c2 := by
  rcases fin6_cases c1 with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases fin6_cases c2 with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl
  | ⟨n + 2, h⟩ => omega

theorem k_entry_flat (j l : Fin 3) (a b : Fin 2) :
    lMul (lStar (kTerm j.val a.val l.val b.val)) (kTerm j.val a.val l.val b.val) =
      { e0 := 0, e1 := 0, e2 := 0, coeff := (1, 0) } := by
  rcases fin3_trichotomy j with rfl | rfl | rfl
  all_goals rcases fin3_trichotomy l with rfl | rfl | rfl
  all_goals rcases fin2_cases a with rfl | rfl
  all_goals rcases fin2_cases b with rfl | rfl
  all_goals decide

-- Dephased pair algebra. Both matrices fully dephased implies `S_00` has
-- squared modulus `36`, so the cross sums are not all unimodular.

structure StarRing (α : Type) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  star : α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_comm : ∀ a b, mul a b = mul b a
  star_one : star one = one
  star_add : ∀ a b, star (add a b) = add (star a) (star b)
  star_star : ∀ a, star (star a) = a
  star_mul : ∀ a b, star (mul a b) = mul (star b) (star a)

def natCast {α} (R : StarRing α) : Nat → α
  | 0 => R.zero
  | n + 1 => R.add (natCast R n) R.one

theorem add_idem_zero {α} (R : StarRing α) {a : α} (h : a = R.add a a) : a = R.zero := by
  have hneg : R.add (R.neg a) a = R.zero := by rw [R.add_comm, R.add_neg]
  have : R.zero = a := by
    calc
      R.zero = R.add (R.neg a) a := by rw [hneg]
      _ = R.add (R.neg a) (R.add a a) := congrArg (fun t => R.add (R.neg a) t) h
      _ = R.add (R.add (R.neg a) a) a := by rw [R.add_assoc]
      _ = R.add R.zero a := by rw [hneg]
      _ = a := R.zero_add a
  exact this.symm

theorem star_zero {α} (R : StarRing α) : R.star R.zero = R.zero := by
  have h : R.star R.zero = R.add (R.star R.zero) (R.star R.zero) := by
    have hz : R.zero = R.add R.zero R.zero := (R.add_zero R.zero).symm
    exact (congrArg R.star hz).trans (R.star_add R.zero R.zero)
  exact add_idem_zero R h

theorem mul_zero_right {α} (R : StarRing α) (a : α) : R.mul a R.zero = R.zero := by
  have h : R.mul a R.zero = R.add (R.mul a R.zero) (R.mul a R.zero) := by
    rw [← R.mul_add, R.add_zero]
  exact add_idem_zero R h

theorem star_natCast {α} (R : StarRing α) (n : Nat) :
    R.star (natCast R n) = natCast R n := by
  induction n with
  | zero => simp [natCast, star_zero]
  | succ n ih => simp [natCast, R.star_add, ih, R.star_one]

theorem natCast_add {α} (R : StarRing α) (m n : Nat) :
    natCast R (m + n) = R.add (natCast R m) (natCast R n) := by
  induction n with
  | zero => simp [natCast, R.add_zero]
  | succ n ih =>
    simp [natCast, ih, R.add_assoc]

theorem mul_natCast_natCast {α} (R : StarRing α) (m n : Nat) :
    R.mul (natCast R m) (natCast R n) = natCast R (m * n) := by
  induction n with
  | zero => simp [natCast, mul_zero_right]
  | succ n ih =>
    rw [natCast, R.mul_add, ih, R.mul_one, Nat.mul_succ, natCast_add]

def ringSum {α} (R : StarRing α) : (n : Nat) → (Fin n → α) → α
  | 0, _ => R.zero
  | n + 1, f => R.add (ringSum R n (fun i => f i.castSucc)) (f (Fin.last n))

theorem ringSum_congr {α} (R : StarRing α) {n : Nat} {f g : Fin n → α}
    (h : ∀ i, f i = g i) : ringSum R n f = ringSum R n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold ringSum
    rw [ih (fun i => h _), h]

theorem ringSum_one {α} (R : StarRing α) (n : Nat) :
    ringSum R n (fun _ => R.one) = natCast R n := by
  induction n with
  | zero => simp [ringSum, natCast]
  | succ n ih =>
    unfold ringSum natCast
    rw [ih]

structure Dephased {α} (R : StarRing α) (H : Fin 6 → Fin 6 → α) : Prop where
  border_row : ∀ c, H 0 c = R.one
  border_col : ∀ r, H r 0 = R.one
  unimodular : ∀ r c, R.mul (R.star (H r c)) (H r c) = R.one
  rows_orth : ∀ r s, r ≠ s →
    ringSum R 6 (fun c => R.mul (R.star (H r c)) (H s c)) = R.zero
  cols_orth : ∀ c d, c ≠ d →
    ringSum R 6 (fun r => R.mul (R.star (H r c)) (H r d)) = R.zero

theorem row_sum_first {α} (R : StarRing α) (H : Fin 6 → Fin 6 → α)
    (h : Dephased R H) :
    ringSum R 6 (fun c => H 0 c) = natCast R 6 := by
  have hterm : ∀ c, H 0 c = R.one := h.border_row
  rw [ringSum_congr R hterm, ringSum_one]

theorem row_sum_ne {α} (R : StarRing α) (H : Fin 6 → Fin 6 → α)
    (h : Dephased R H) (r : Fin 6) (hr : r ≠ 0) :
    ringSum R 6 (fun c => H r c) = R.zero := by
  have hinner := h.rows_orth 0 r (Ne.symm hr)
  have hterm : ∀ c, R.mul (R.star (H 0 c)) (H r c) = H r c := by
    intro c
    rw [h.border_row, R.star_one, R.one_mul]
  rw [ringSum_congr R hterm] at hinner
  exact hinner

theorem col_sum_first {α} (R : StarRing α) (H : Fin 6 → Fin 6 → α)
    (h : Dephased R H) :
    ringSum R 6 (fun r => H r 0) = natCast R 6 := by
  have hterm : ∀ r, H r 0 = R.one := h.border_col
  rw [ringSum_congr R hterm, ringSum_one]

theorem col_sum_ne {α} (R : StarRing α) (H : Fin 6 → Fin 6 → α)
    (h : Dephased R H) (c : Fin 6) (hc : c ≠ 0) :
    ringSum R 6 (fun r => H r c) = R.zero := by
  have hinner := h.cols_orth 0 c (Ne.symm hc)
  have hterm : ∀ r, R.mul (R.star (H r 0)) (H r c) = H r c := by
    intro r
    rw [h.border_col, R.star_one, R.one_mul]
  rw [ringSum_congr R hterm] at hinner
  exact hinner

theorem right_from_left {α} (R : StarRing α) (z : α)
    (hz : R.mul (R.star z) z = R.one) : R.mul z (R.star z) = R.one := by
  rw [R.mul_comm, hz]

theorem quotient_unit {α} (R : StarRing α) (H : Fin 6 → Fin 6 → α)
    (h : Dephased R H) (r s : Fin 6) (c : Fin 6) :
    R.mul (R.star (R.mul (R.star (H r c)) (H s c)))
      (R.mul (R.star (H r c)) (H s c)) = R.one := by
  have hstar : R.star (R.mul (R.star (H r c)) (H s c)) =
      R.mul (R.star (H s c)) (H r c) := by
    rw [R.star_mul, R.star_star]
  rw [hstar]
  have hgroup : R.mul (R.mul (R.star (H s c)) (H r c))
      (R.mul (R.star (H r c)) (H s c)) =
      R.mul (R.mul (R.star (H s c)) (R.mul (H r c) (R.star (H r c)))) (H s c) := by
    rw [R.mul_assoc, R.mul_assoc, R.mul_assoc]
  rw [hgroup, right_from_left R _ (h.unimodular r c), R.mul_one, h.unimodular s c]

/-- Row orthogonality only. Column sums are not an input of this identity. -/
theorem quotient_sum {α} (R : StarRing α) (H : Fin 6 → Fin 6 → α)
    (h : Dephased R H) (r s : Fin 6) (hrs : r ≠ s) :
    ringSum R 6 (fun c => R.mul (R.star (H r c)) (H s c)) = R.zero :=
  h.rows_orth r s hrs

def cross {α} (R : StarRing α) (H K : Fin 6 → Fin 6 → α) (i j : Fin 6) : α :=
  ringSum R 6 fun c => R.mul (R.star (H c i)) (K c j)

theorem cross_self_off {α} (R : StarRing α) (H : Fin 6 → Fin 6 → α)
    (h : Dephased R H) (i j : Fin 6) (hij : i ≠ j) : cross R H H i j = R.zero :=
  h.cols_orth i j hij

theorem cross_first_row {α} (R : StarRing α) (H K : Fin 6 → Fin 6 → α)
    (hH : Dephased R H) (_hK : Dephased R K) (j : Fin 6) :
    cross R H K 0 j = ringSum R 6 (fun c => K c j) := by
  have hterm : ∀ c, R.mul (R.star (H c 0)) (K c j) = K c j := by
    intro c
    rw [hH.border_col, R.star_one, R.one_mul]
  simpa [cross] using ringSum_congr R hterm

theorem cross_first_row_ne {α} (R : StarRing α) (H K : Fin 6 → Fin 6 → α)
    (hH : Dephased R H) (hK : Dephased R K) (j : Fin 6) (hj : j ≠ 0) :
    cross R H K 0 j = R.zero := by
  rw [cross_first_row R H K hH hK, col_sum_ne R K hK j hj]

theorem cross_zero_norm_sq {α} (R : StarRing α) (H K : Fin 6 → Fin 6 → α)
    (hH : Dephased R H) (hK : Dephased R K) :
    R.mul (R.star (cross R H K 0 0)) (cross R H K 0 0) = natCast R 36 := by
  have hcross : cross R H K 0 0 = natCast R 6 := by
    rw [cross_first_row R H K hH hK, col_sum_first R K hK]
  rw [hcross, star_natCast, mul_natCast_natCast]

/-- For H/√6 and K/√6 the physical unbiased target is |(H†K)ᵢⱼ|² = 6. -/
theorem dephased_cross_not_unbiased {α} (R : StarRing α) (H K : Fin 6 → Fin 6 → α)
    (hH : Dephased R H) (hK : Dephased R K)
    (hinj : ∀ m n, natCast R m = natCast R n → m = n) :
    ¬ ∀ i j, R.mul (R.star (cross R H K i j)) (cross R H K i j) = natCast R 6 := by
  intro hall
  exact (by decide : 36 ≠ 6) (hinj 36 6 ((cross_zero_norm_sq R H K hH hK).symm.trans (hall 0 0)))

theorem dephased_cross_not_all_unimodular {α} (R : StarRing α)
    (H K : Fin 6 → Fin 6 → α) (hH : Dephased R H) (hK : Dephased R K)
    (hinj : ∀ m n, natCast R m = natCast R n → m = n) :
    ¬ ∀ i j, R.mul (R.star (cross R H K i j)) (cross R H K i j) = R.one := by
  intro hall
  have h00 := hall 0 0
  rw [cross_zero_norm_sq R H K hH hK] at h00
  have hone : R.one = natCast R 1 := by
    simp [natCast, R.zero_add]
  rw [hone] at h00
  have hnum := hinj 36 1 h00
  cases hnum

end MUB.ConditionalGap
