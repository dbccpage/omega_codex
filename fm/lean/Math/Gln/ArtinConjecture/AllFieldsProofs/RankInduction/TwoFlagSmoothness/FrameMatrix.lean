import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagSmoothness.Defs
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ExchangeFrameAlgebra
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂
open scoped Classical
variable {n : ℕ} {R : Type} [CommRing R] {c m : ℕ}

def InFrameInterval (c m : ℕ) (b : Bool) (i : Fin (n + 1)) : Prop :=
  if b then c ≤ i.1 ∧ i.1 ≤ c + m else c + m + 1 ≤ i.1 ∧ i.1 ≤ c + 2 * m + 1

theorem val_exchangeIndexMap (h : c + 2 * m + 1 ≤ n) (i : Fin (n + 1)) : (exchangeIndexMap c m i).1 = exchangeIntervals c m i.1 := by
  have := i.2
  simp only [exchangeIndexMap, Fin.val_ofNat]
  refine Nat.mod_eq_of_lt ?_
  unfold exchangeIntervals; split_ifs <;> omega

theorem exchange_val_cases (h : c + 2 * m + 1 ≤ n) (i : Fin (n + 1)) : (c ≤ i.1 ∧ i.1 ≤ c + m ∧ (exchangeIndexMap c m i).1 = i.1 + m + 1) ∨
    (c + m + 1 ≤ i.1 ∧ i.1 ≤ c + 2 * m + 1 ∧ (exchangeIndexMap c m i).1 + m + 1 = i.1) ∨ ((i.1 < c ∨ c + 2 * m + 1 < i.1) ∧ (exchangeIndexMap c m i).1 = i.1) := by
  rw [val_exchangeIndexMap h]; unfold exchangeIntervals; split_ifs <;> omega
theorem in_t {i : Fin (n + 1)} : InFrameInterval c m true i ↔ c ≤ i.1 ∧ i.1 ≤ c + m := Iff.rfl
theorem in_f {i : Fin (n + 1)} : InFrameInterval c m false i ↔ c + m + 1 ≤ i.1 ∧ i.1 ≤ c + 2 * m + 1 := Iff.rfl
theorem out_t {i k : Fin (n + 1)} : Out true i k ↔ k.1 < i.1 := Iff.rfl
theorem out_f {i k : Fin (n + 1)} : Out false i k ↔ i.1 < k.1 := Iff.rfl

theorem exchangeIntervals_exchangeIntervals (i : ℕ) : exchangeIntervals c m (exchangeIntervals c m i) = i := by
  unfold exchangeIntervals; split_ifs <;> omega

theorem exchange_exchange_eq_self (h : c + 2 * m + 1 ≤ n) (i : Fin (n + 1)) : exchangeIndexMap c m (exchangeIndexMap c m i) = i :=
  Fin.ext (by rw [val_exchangeIndexMap h, val_exchangeIndexMap h, exchangeIntervals_exchangeIntervals])

theorem in_exchangeIndexMap_iff (h : c + 2 * m + 1 ≤ n) (b : Bool) (i : Fin (n + 1)) : InFrameInterval c m b (exchangeIndexMap c m i) ↔ InFrameInterval c m (!b) i := by
  cases b <;> simp only [InFrameInterval, val_exchangeIndexMap h, exchangeIntervals] <;> split_ifs <;> simp_all <;> omega

theorem not_in_both {b : Bool} {i : Fin (n + 1)} (h : InFrameInterval c m b i) : ¬ InFrameInterval c m (!b) i := by
  cases b <;> simp only [InFrameInterval] at * <;> simp_all <;> omega

def sel (c m : ℕ) (b : Bool) : Mat n R := .of fun i k => if InFrameInterval c m b i ∧ k = exchangeIndexMap c m i then 1 else 0

theorem selection_mul_apply_indexMap (b : Bool) (y : Mat n R) (i k) : (sel c m b * y : Mat n R) i k = if InFrameInterval c m b i then y (exchangeIndexMap c m i) k else 0 := by
  by_cases h : InFrameInterval c m b i <;> simp [sel, Matrix.mul_apply, h]

theorem mul_selection_apply_indexMap (h : c + 2 * m + 1 ≤ n) (b : Bool) (y : Mat n R) (i k) :
    (y * sel c m b : Mat n R) i k = if InFrameInterval c m (!b) k then y i (exchangeIndexMap c m k) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (exchangeIndexMap c m k)]
  · simp [sel, in_exchangeIndexMap_iff h, exchange_exchange_eq_self h]
  · intro a _ ha
    have : k ≠ exchangeIndexMap c m a := fun e => ha (by rw [e, exchange_exchange_eq_self h])
    simp [sel, this]
  · simp

theorem selection_mul_self_eq_zero (h : c + 2 * m + 1 ≤ n) (b : Bool) : (sel c m b * sel c m b : Mat n R) = 0 := by
  ext i k
  rw [selection_mul_apply_indexMap]
  split_ifs with a
  · have : ¬ InFrameInterval c m b (exchangeIndexMap c m i) := by rw [in_exchangeIndexMap_iff h]; exact not_in_both a
    simp [sel, this]
  · rfl

def frameTriangleWeight (b : Bool) (t : Fin n → R) (i k : Fin (n + 1)) : R := if b then wt t i k else wt t k i
def toWeightedMat (b : Bool) (t : Fin n → R) (y : Mat n R) : Mat n R := .of fun i k => frameTriangleWeight b t i k * y i k

theorem entryWeight_mul_entryWeight (b : Bool) (t : Fin n → R) (i a k) : frameTriangleWeight b t i a * frameTriangleWeight b t a k = cst t i a k * frameTriangleWeight b t i k := by
  cases b
  · simp only [frameTriangleWeight, Bool.false_eq_true, if_false]; rw [mul_comm, wt_mul, cst_symm]
  · simp only [frameTriangleWeight, if_true]; exact wt_mul t i a k

theorem toWeightedMat_omul (b : Bool) (t : Fin n → R) (x y : Mat n R) : toWeightedMat b t (triangularAlgebraMul t x y) = toWeightedMat b t x * toWeightedMat b t y := by
  ext i k
  simp only [toWeightedMat, Matrix.of_apply, orderMul_apply, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by linear_combination -x i a * y a k * entryWeight_mul_entryWeight b t i a k

theorem entryWeight_eq_one_of_not_out {b : Bool} (t : Fin n → R) {i k : Fin (n + 1)} (h : ¬ Out b i k) : frameTriangleWeight b t i k = 1 := by
  cases b <;> simp only [frameTriangleWeight, Out] at * <;> exact wt_of_le t (by simpa using h)

theorem toWeightedMat_tri {b : Bool} (t : Fin n → R) {y : Mat n R} (h : y ∈ tri n R b) : toWeightedMat b t y = y := by
  ext i k
  by_cases o : Out b i k
  · simp [toWeightedMat, h i k o]
  · simp [toWeightedMat, entryWeight_eq_one_of_not_out t o]

def xN (c m : ℕ) (b : Bool) (ζ : R) (t : Fin n → R) : Mat n R :=
  let N : Mat n R := .of fun i k => if c ≤ k.1 ∧ k.1 ≤ c + m ∧ i.1 = k.1 + m + 1 then
    ζ * ∏ j : Fin n with (c ≤ j.1 ∧ j.1 ≤ c + 2 * m) ∧ ¬ (k.1 ≤ j.1 ∧ j.1 < i.1), t j else 0
  if b then N else N.transpose
def xU (c m : ℕ) (ζ : R) (t : Fin n → R) : R := ζ * ∏ j : Fin n with c ≤ j.1 ∧ j.1 ≤ c + 2 * m, t j

theorem wt_split (t : Fin n → R) {i k : Fin (n + 1)} (hk : c ≤ k.1) (hi : i.1 ≤ c + 2 * m + 1) :
    wt t i k * ∏ j : Fin n with (c ≤ j.1 ∧ j.1 ≤ c + 2 * m) ∧ ¬ (k.1 ≤ j.1 ∧ j.1 < i.1), t j =
      ∏ j : Fin n with c ≤ j.1 ∧ j.1 ≤ c + 2 * m, t j := by
  simp only [wt, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> first | ring1 | omega

theorem xN_supp (h : c + 2 * m + 1 ≤ n) {b : Bool} {ζ : R} {t : Fin n → R} {i k} (ne : xN c m b ζ t i k ≠ 0) :
    InFrameInterval c m (!b) i ∧ k = exchangeIndexMap c m i := by
  cases b <;> simp only [xN, Bool.false_eq_true, if_false, if_true, Matrix.transpose_apply, Matrix.of_apply] at ne <;>
    have := (ite_ne_right_iff.1 ne).1 <;> refine ⟨by simp [InFrameInterval]; omega, Fin.ext ?_⟩ <;> rw [val_exchangeIndexMap h] <;> unfold exchangeIntervals <;>
    split_ifs <;> omega

theorem toWeightedMat_xN (h : c + 2 * m + 1 ≤ n) (b : Bool) (ζ : R) (t : Fin n → R) :
    toWeightedMat b t (xN c m b ζ t) = xU c m ζ t • sel c m (!b) := by
  ext i k
  simp only [toWeightedMat, sel, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with a
  · obtain ⟨a, rfl⟩ := a
    have v := val_exchangeIndexMap h (m := m) (c := c) i
    cases b
    · simp only [InFrameInterval, Bool.not_false, if_true] at a
      have v' : (exchangeIndexMap c m i).1 = i.1 + m + 1 := by rw [v, exchangeIntervals, if_pos a]
      simp only [xN, frameTriangleWeight, Bool.false_eq_true, if_false, Matrix.transpose_apply, Matrix.of_apply]
      rw [if_pos (by omega), xU, ← wt_split t (i := exchangeIndexMap c m i) (k := i) (c := c) (m := m) a.1 (by omega)]; ring
    · simp only [InFrameInterval, Bool.not_true, Bool.false_eq_true, if_false] at a
      have v' : (exchangeIndexMap c m i).1 = i.1 - m - 1 := by rw [v, exchangeIntervals, if_neg (by omega), if_pos a]
      simp only [xN, frameTriangleWeight, if_true, Matrix.of_apply]
      rw [if_pos (by omega), xU, ← wt_split t (i := i) (k := exchangeIndexMap c m i) (c := c) (m := m) (by omega) (by omega)]; ring
  · rw [mul_zero]
    by_cases z : xN c m b ζ t i k = 0
    · rw [z, mul_zero]
    · exact absurd (xN_supp h z) a

theorem exchangeNilpotent_mul_eq_zero (h : c + 2 * m + 1 ≤ n) (b : Bool) (ζ : R) (t : Fin n → R) (z : Mat n R) (i k)
    (H : InFrameInterval c m (!b) i → z (exchangeIndexMap c m i) k = 0) : triangularAlgebraMul t (xN c m b ζ t) z i k = 0 := by
  rw [orderMul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases e : xN c m b ζ t i a = 0
  · simp [e]
  · obtain ⟨a, rfl⟩ := xN_supp h e; simp [H a]

theorem mul_exchangeNilpotent_eq_zero (h : c + 2 * m + 1 ≤ n) (b : Bool) (ζ : R) (t : Fin n → R) (z : Mat n R) (i k)
    (H : InFrameInterval c m b k → z i (exchangeIndexMap c m k) = 0) : triangularAlgebraMul t z (xN c m b ζ t) i k = 0 := by
  rw [orderMul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases e : xN c m b ζ t a k = 0
  · simp [e]
  · obtain ⟨a', rfl⟩ := xN_supp h e
    rw [in_exchangeIndexMap_iff h, exchange_exchange_eq_self h] at H; simp [H a']

theorem xN_sq (h : c + 2 * m + 1 ≤ n) (b : Bool) (ζ : R) (t : Fin n → R) : triangularAlgebraMul t (xN c m b ζ t) (xN c m b ζ t) = 0 := by
  ext i k
  refine exchangeNilpotent_mul_eq_zero h b ζ t _ i k fun a => by_contra fun e => ?_
  have := (xN_supp h e).1
  rw [in_exchangeIndexMap_iff h] at this
  exact not_in_both a this

theorem out_of_in (h : c + 2 * m + 1 ≤ n) {b : Bool} {i : Fin (n + 1)} (a : InFrameInterval c m (!b) i) : Out b i (exchangeIndexMap c m i) := by
  have v := val_exchangeIndexMap h (m := m) (c := c) i
  cases b <;> simp only [InFrameInterval, Out, exchangeIntervals, Fin.lt_def] at * <;> simp_all <;> split_ifs at * <;> omega

theorem out_asymm {b : Bool} {i k : Fin (n + 1)} (a : Out b i k) : ¬ Out (!b) i k := by
  cases b <;> simp only [Out] at * <;> simp_all <;> omega
theorem not_out_self (b : Bool) (i : Fin (n + 1)) : ¬ Out b i i := by cases b <;> simp [Out]

theorem isUni_xN (h : c + 2 * m + 1 ≤ n) (b : Bool) (ζ : R) (t : Fin n → R) : IsUni (!b) (1 + xN c m b ζ t) := by
  have z (i k) (o : ¬ Out b i k) : xN c m b ζ t i k = 0 := by_contra fun e => by
    obtain ⟨a, rfl⟩ := xN_supp h e; exact o (out_of_in h a)
  refine ⟨fun i k o => ?_, fun i => by simp [z i i (not_out_self b i)]⟩
  have : i ≠ k := by rintro rfl; exact not_out_self _ _ o
  simp [this, z i k fun o' => out_asymm o' o]

theorem unipotentInv_exchangeNilpotent (h : c + 2 * m + 1 ≤ n) (b : Bool) (ζ : R) (t : Fin n → R) : uinv t (1 + xN c m b ζ t) = 1 + -xN c m b ζ t := by
  have e : triangularAlgebraMul t (uinv t (1 + xN c m b ζ t)) (1 + xN c m b ζ t) = 1 := congrArg El.y ((isUni_xN h b ζ t).uinv t).2.1
  have e' : triangularAlgebraMul t (1 + xN c m b ζ t) (1 + -xN c m b ζ t) = 1 := by
    rw [← neg_one_smul R (xN c m b ζ t), orderMul_add, add_orderMul, add_orderMul, orderMul_smul, orderMul_smul, xN_sq h]; simp
  have := orderMul_assoc t (uinv t (1 + xN c m b ζ t)) (1 + xN c m b ζ t) (1 + -xN c m b ζ t)
  rw [e, e', one_orderMul, orderMul_one] at this
  exact this.symm

theorem uconj_y (h : c + 2 * m + 1 ≤ n) (b : Bool) (ζ : R) (t : Fin n → R) (g : El n R) :
    (unipotentConj t (1 + xN c m b ζ t) g).y = g.y + triangularAlgebraMul t g.y (xN c m b ζ t) - triangularAlgebraMul t (xN c m b ζ t) g.y -
      triangularAlgebraMul t (triangularAlgebraMul t (xN c m b ζ t) g.y) (xN c m b ζ t) := by
  simp only [unipotentConj, groupMul_y_eq_algebraMul, unipotentInv_exchangeNilpotent h]
  rw [← neg_one_smul R (xN c m b ζ t)]
  simp only [orderMul_add, add_orderMul, smul_orderMul, one_orderMul, orderMul_one]
  simp only [neg_one_smul]; abel

theorem entryWeight_mul_unipotentConj_eq (h : c + 2 * m + 1 ≤ n) (b : Bool) (ζ : R) (t : Fin n → R) (g : El n R) (hg : g.y ∈ tri n R b) (i k) :
    frameTriangleWeight b t i k * (unipotentConj t (1 + xN c m b ζ t) g).y i k = g.y i k + xU c m ζ t * (if InFrameInterval c m b k then g.y i (exchangeIndexMap c m k) else 0)
      - xU c m ζ t * (if InFrameInterval c m (!b) i then g.y (exchangeIndexMap c m i) k else 0)
      - xU c m ζ t * xU c m ζ t * (if InFrameInterval c m b k then if InFrameInterval c m (!b) i then g.y (exchangeIndexMap c m i) (exchangeIndexMap c m k) else 0 else 0) := by
  have e : toWeightedMat b t (unipotentConj t (1 + xN c m b ζ t) g).y = g.y + g.y * (xU c m ζ t • sel c m (!b)) - (xU c m ζ t • sel c m (!b)) * g.y
      - (xU c m ζ t • sel c m (!b)) * g.y * (xU c m ζ t • sel c m (!b)) := by
    rw [← toWeightedMat_xN h, ← toWeightedMat_tri t hg, ← toWeightedMat_omul, ← toWeightedMat_omul, ← toWeightedMat_omul, toWeightedMat_tri t hg, uconj_y h]
    ext i k
    have := congrFun₂ (toWeightedMat_tri t hg) i k
    simp only [toWeightedMat, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply] at *
    linear_combination this
  have := congrFun₂ e i k
  simp only [toWeightedMat, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul, mul_selection_apply_indexMap h, selection_mul_apply_indexMap, Bool.not_not] at this
  rw [this]; ring

theorem uconj_zero (h : c + 2 * m + 1 ≤ n) (b : Bool) (ζ : R) (t : Fin n → R) (g : El n R) (i k) (h0 : g.y i k = 0)
    (h1 : InFrameInterval c m b k → g.y i (exchangeIndexMap c m k) = 0) (h2 : InFrameInterval c m (!b) i → g.y (exchangeIndexMap c m i) k = 0)
    (h3 : InFrameInterval c m b k → InFrameInterval c m (!b) i → g.y (exchangeIndexMap c m i) (exchangeIndexMap c m k) = 0) : (unipotentConj t (1 + xN c m b ζ t) g).y i k = 0 := by
  rw [uconj_y h]
  simp only [Matrix.add_apply, Matrix.sub_apply, h0, mul_exchangeNilpotent_eq_zero h b ζ t _ i k h1, exchangeNilpotent_mul_eq_zero h b ζ t _ i k h2,
    mul_exchangeNilpotent_eq_zero h b ζ t _ i k fun a => exchangeNilpotent_mul_eq_zero h b ζ t _ i _ (h3 a)]
  simp

theorem detVariation_zero_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (s : R) : detDifferenceQuotient A 0 s = 0 := by
  have : (Matrix.of fun i k => Polynomial.C (A i k) + Polynomial.X * Polynomial.C ((0 : Matrix ι ι R) i k)) =
      (Polynomial.C : R →+* Polynomial R).mapMatrix A := by ext1; simp
  rw [detDifferenceQuotient, this, ← RingHom.map_det]; simp

theorem uconj_e (h : c + 2 * m + 1 ≤ n) (b : Bool) (ζ : R) (t : Fin n → R) (g : El n R) (j : Fin n) (hj : j.1 < c ∨ c + 2 * m < j.1) :
    (unipotentConj t (1 + xN c m b ζ t) g).e j = g.e j := by
  have z (i k : Fin (n + 1)) (a : (j.1 < i.1) ≠ (j.1 < k.1)) : xN c m b ζ t i k = 0 := by_contra fun e => by
    obtain ⟨a', rfl⟩ := xN_supp h e
    have v := exchange_val_cases h i
    apply a; apply propext
    cases b <;> simp only [in_t, in_f, Bool.not_true, Bool.not_false] at a' <;> omega
  have o (i k : Fin (n + 1)) (a : (j.1 < i.1) ≠ (j.1 < k.1)) : (1 : Mat n R) i k = 0 := by
    have : i ≠ k := by rintro rfl; exact a rfl
    simp [this]
  have d1 (y : Mat n R) : defect t j y (1 + xN c m b ζ t) = 0 := by
    rw [defect, show cross t j y (1 + xN c m b ζ t) = 0 from ?_, detVariation_zero_eq_zero]
    ext i k
    rw [cross, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    have q : (j.1 < a.1.1) ≠ (j.1 < k.1.1) := fun e => a.2 (e ▸ k.2)
    simp [z _ _ q, o _ _ q]
  have d2 (y : Mat n R) : defect t j (1 + -xN c m b ζ t) y = 0 := by
    rw [defect, show cross t j (1 + -xN c m b ζ t) y = 0 from ?_, detVariation_zero_eq_zero]
    ext i k
    rw [cross, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    have q : (j.1 < i.1.1) ≠ (j.1 < a.1.1) := fun e => a.2 (e ▸ i.2)
    simp [z _ _ q, o _ _ q]
  have u := isUni_xN h b ζ t
  have m1 : minor t j (1 + xN c m b ζ t) = 1 := by rw [minor_tri t u.1]; exact Finset.prod_eq_one fun i _ => u.2 i
  have u' := (u.uinv t).1
  rw [unipotentInv_exchangeNilpotent h] at u'
  have m2 : minor t j (1 + -xN c m b ζ t) = 1 := by rw [minor_tri t u'.1]; exact Finset.prod_eq_one fun i _ => u'.2 i
  simp [unipotentConj, groupLaw₂, unipotentInv_exchangeNilpotent h, d1, d2, m1, m2]

end ArtinAllFieldsProofs.ExchangeFrameAlgebra
