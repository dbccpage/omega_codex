import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LocalSpaces
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.LocusNewCoordinate
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}

def exchangeIntervals (c m i : ℕ) : ℕ := if c ≤ i ∧ i ≤ c + m then i + m + 1 else if c + m + 1 ≤ i ∧ i ≤ c + 2 * m + 1 then i - m - 1 else i
def exchangeIntervalsFin (c m : ℕ) (i : Fin (n + 1)) : Fin (n + 1) := Fin.ofNat _ (exchangeIntervals c m i.1)
section
variable {R : Type} [CommRing R]
def xMat (c m : ℕ) (W : Set (WildPrime F)) (ζ : R) (t : Fin n → R) (v : WildPrime F) : Mat n R :=
  let N : Mat n R := .of fun i k => if c ≤ k.1 ∧ k.1 ≤ c + m ∧ i.1 = k.1 + m + 1 then
    ζ * ∏ j : Fin n with (c ≤ j.1 ∧ j.1 ≤ c + 2 * m) ∧ ¬ (k.1 ≤ j.1 ∧ j.1 < i.1), t j else 0
  1 + if v ∈ W then if up v.1 then N else N.transpose else 0
end
variable {R : Type} [CommRing R] {c m : ℕ}

def InExchangeInterval (c m : ℕ) (b : Bool) (i : Fin (n + 1)) : Prop :=
  if b then c ≤ i.1 ∧ i.1 ≤ c + m else c + m + 1 ≤ i.1 ∧ i.1 ≤ c + 2 * m + 1

theorem val_exchangeIntervalsFin (h : c + 2 * m + 1 ≤ n) (i : Fin (n + 1)) : (exchangeIntervalsFin c m i).1 = exchangeIntervals c m i.1 := by
  have := i.2
  simp only [exchangeIntervalsFin, Fin.val_ofNat]
  refine Nat.mod_eq_of_lt ?_
  unfold exchangeIntervals; split_ifs <;> omega

theorem exchange_val_cases (h : c + 2 * m + 1 ≤ n) (i : Fin (n + 1)) : (c ≤ i.1 ∧ i.1 ≤ c + m ∧ (exchangeIntervalsFin c m i).1 = i.1 + m + 1) ∨
    (c + m + 1 ≤ i.1 ∧ i.1 ≤ c + 2 * m + 1 ∧ (exchangeIntervalsFin c m i).1 + m + 1 = i.1) ∨ ((i.1 < c ∨ c + 2 * m + 1 < i.1) ∧ (exchangeIntervalsFin c m i).1 = i.1) := by
  rw [val_exchangeIntervalsFin h]; unfold exchangeIntervals; split_ifs <;> omega
theorem in_t {i : Fin (n + 1)} : InExchangeInterval c m true i ↔ c ≤ i.1 ∧ i.1 ≤ c + m := Iff.rfl
theorem in_f {i : Fin (n + 1)} : InExchangeInterval c m false i ↔ c + m + 1 ≤ i.1 ∧ i.1 ≤ c + 2 * m + 1 := Iff.rfl
theorem out_t {i k : Fin (n + 1)} : Out true i k ↔ k.1 < i.1 := Iff.rfl
theorem out_f {i k : Fin (n + 1)} : Out false i k ↔ i.1 < k.1 := Iff.rfl

theorem exchangeIntervals_exchangeIntervals (i : ℕ) : exchangeIntervals c m (exchangeIntervals c m i) = i := by
  unfold exchangeIntervals; split_ifs <;> omega

theorem exchange_exchange_eq_self (h : c + 2 * m + 1 ≤ n) (i : Fin (n + 1)) : exchangeIntervalsFin c m (exchangeIntervalsFin c m i) = i :=
  Fin.ext (by rw [val_exchangeIntervalsFin h, val_exchangeIntervalsFin h, exchangeIntervals_exchangeIntervals])

theorem in_exchangeIntervalsFin_iff (h : c + 2 * m + 1 ≤ n) (b : Bool) (i : Fin (n + 1)) : InExchangeInterval c m b (exchangeIntervalsFin c m i) ↔ InExchangeInterval c m (!b) i := by
  cases b <;> simp only [InExchangeInterval, val_exchangeIntervalsFin h, exchangeIntervals] <;> split_ifs <;> simp_all <;> omega

theorem not_in_both {b : Bool} {i : Fin (n + 1)} (h : InExchangeInterval c m b i) : ¬ InExchangeInterval c m (!b) i := by
  cases b <;> simp only [InExchangeInterval] at * <;> simp_all <;> omega

def sel (c m : ℕ) (b : Bool) : Mat n R := .of fun i k => if InExchangeInterval c m b i ∧ k = exchangeIntervalsFin c m i then 1 else 0

theorem selection_mul_apply (b : Bool) (y : Mat n R) (i k) : (sel c m b * y : Mat n R) i k = if InExchangeInterval c m b i then y (exchangeIntervalsFin c m i) k else 0 := by
  by_cases h : InExchangeInterval c m b i <;> simp [sel, Matrix.mul_apply, h]

theorem mul_selection_apply (h : c + 2 * m + 1 ≤ n) (b : Bool) (y : Mat n R) (i k) :
    (y * sel c m b : Mat n R) i k = if InExchangeInterval c m (!b) k then y i (exchangeIntervalsFin c m k) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (exchangeIntervalsFin c m k)]
  · simp [sel, in_exchangeIntervalsFin_iff h, exchange_exchange_eq_self h]
  · intro a _ ha
    have : k ≠ exchangeIntervalsFin c m a := fun e => ha (by rw [e, exchange_exchange_eq_self h])
    simp [sel, this]
  · simp

theorem selection_mul_self (h : c + 2 * m + 1 ≤ n) (b : Bool) : (sel c m b * sel c m b : Mat n R) = 0 := by
  ext i k
  rw [selection_mul_apply]
  split_ifs with a
  · have : ¬ InExchangeInterval c m b (exchangeIntervalsFin c m i) := by rw [in_exchangeIntervalsFin_iff h]; exact not_in_both a
    simp [sel, this]
  · rfl

def triangleWeight (b : Bool) (t : Fin n → R) (i k : Fin (n + 1)) : R := if b then wt t i k else wt t k i
def toWeightedMat (b : Bool) (t : Fin n → R) (y : Mat n R) : Mat n R := .of fun i k => triangleWeight b t i k * y i k

theorem entryWeight_mul (b : Bool) (t : Fin n → R) (i a k) : triangleWeight b t i a * triangleWeight b t a k = cst t i a k * triangleWeight b t i k := by
  cases b
  · simp only [triangleWeight, Bool.false_eq_true, if_false]; rw [mul_comm, wt_mul, cst_symm]
  · simp only [triangleWeight, if_true]; exact wt_mul t i a k

theorem toWeightedMat_omul (b : Bool) (t : Fin n → R) (x y : Mat n R) : toWeightedMat b t (triangularAlgebraMul t x y) = toWeightedMat b t x * toWeightedMat b t y := by
  ext i k
  simp only [toWeightedMat, Matrix.of_apply, orderMul_apply, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by linear_combination -x i a * y a k * entryWeight_mul b t i a k

theorem entryWeight_of_not_out {b : Bool} (t : Fin n → R) {i k : Fin (n + 1)} (h : ¬ Out b i k) : triangleWeight b t i k = 1 := by
  cases b <;> simp only [triangleWeight, Out] at * <;> exact wt_of_le t (by simpa using h)

theorem toWeightedMat_tri {b : Bool} (t : Fin n → R) {y : Mat n R} (h : y ∈ tri n R b) : toWeightedMat b t y = y := by
  ext i k
  by_cases o : Out b i k
  · simp [toWeightedMat, h i k o]
  · simp [toWeightedMat, entryWeight_of_not_out t o]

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
    InExchangeInterval c m (!b) i ∧ k = exchangeIntervalsFin c m i := by
  cases b <;> simp only [xN, Bool.false_eq_true, if_false, if_true, Matrix.transpose_apply, Matrix.of_apply] at ne <;>
    have := (ite_ne_right_iff.1 ne).1 <;> refine ⟨by simp [InExchangeInterval]; omega, Fin.ext ?_⟩ <;> rw [val_exchangeIntervalsFin h] <;> unfold exchangeIntervals <;>
    split_ifs <;> omega

theorem toWeightedMat_xN (h : c + 2 * m + 1 ≤ n) (b : Bool) (ζ : R) (t : Fin n → R) :
    toWeightedMat b t (xN c m b ζ t) = xU c m ζ t • sel c m (!b) := by
  ext i k
  simp only [toWeightedMat, sel, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with a
  · obtain ⟨a, rfl⟩ := a
    have v := val_exchangeIntervalsFin h (m := m) (c := c) i
    cases b
    · simp only [InExchangeInterval, Bool.not_false, if_true] at a
      have v' : (exchangeIntervalsFin c m i).1 = i.1 + m + 1 := by rw [v, exchangeIntervals, if_pos a]
      simp only [xN, triangleWeight, Bool.false_eq_true, if_false, Matrix.transpose_apply, Matrix.of_apply]
      rw [if_pos (by omega), xU, ← wt_split t (i := exchangeIntervalsFin c m i) (k := i) (c := c) (m := m) a.1 (by omega)]; ring
    · simp only [InExchangeInterval, Bool.not_true, Bool.false_eq_true, if_false] at a
      have v' : (exchangeIntervalsFin c m i).1 = i.1 - m - 1 := by rw [v, exchangeIntervals, if_neg (by omega), if_pos a]
      simp only [xN, triangleWeight, if_true, Matrix.of_apply]
      rw [if_pos (by omega), xU, ← wt_split t (i := i) (k := exchangeIntervalsFin c m i) (c := c) (m := m) (by omega) (by omega)]; ring
  · rw [mul_zero]
    by_cases z : xN c m b ζ t i k = 0
    · rw [z, mul_zero]
    · exact absurd (xN_supp h z) a

theorem exchangeNilpotent_mul_apply_eq_zero (h : c + 2 * m + 1 ≤ n) (b : Bool) (ζ : R) (t : Fin n → R) (z : Mat n R) (i k)
    (H : InExchangeInterval c m (!b) i → z (exchangeIntervalsFin c m i) k = 0) : triangularAlgebraMul t (xN c m b ζ t) z i k = 0 := by
  rw [orderMul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases e : xN c m b ζ t i a = 0
  · simp [e]
  · obtain ⟨a, rfl⟩ := xN_supp h e; simp [H a]

theorem mul_exchangeNilpotent_apply_eq_zero (h : c + 2 * m + 1 ≤ n) (b : Bool) (ζ : R) (t : Fin n → R) (z : Mat n R) (i k)
    (H : InExchangeInterval c m b k → z i (exchangeIntervalsFin c m k) = 0) : triangularAlgebraMul t z (xN c m b ζ t) i k = 0 := by
  rw [orderMul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases e : xN c m b ζ t a k = 0
  · simp [e]
  · obtain ⟨a', rfl⟩ := xN_supp h e
    rw [in_exchangeIntervalsFin_iff h, exchange_exchange_eq_self h] at H; simp [H a']

theorem xN_sq (h : c + 2 * m + 1 ≤ n) (b : Bool) (ζ : R) (t : Fin n → R) : triangularAlgebraMul t (xN c m b ζ t) (xN c m b ζ t) = 0 := by
  ext i k
  refine exchangeNilpotent_mul_apply_eq_zero h b ζ t _ i k fun a => by_contra fun e => ?_
  have := (xN_supp h e).1
  rw [in_exchangeIntervalsFin_iff h] at this
  exact not_in_both a this

theorem out_of_in (h : c + 2 * m + 1 ≤ n) {b : Bool} {i : Fin (n + 1)} (a : InExchangeInterval c m (!b) i) : Out b i (exchangeIntervalsFin c m i) := by
  have v := val_exchangeIntervalsFin h (m := m) (c := c) i
  cases b <;> simp only [InExchangeInterval, Out, exchangeIntervals, Fin.lt_def] at * <;> simp_all <;> split_ifs at * <;> omega

theorem out_asymm {b : Bool} {i k : Fin (n + 1)} (a : Out b i k) : ¬ Out (!b) i k := by
  cases b <;> simp only [Out] at * <;> simp_all <;> omega
theorem not_out_self (b : Bool) (i : Fin (n + 1)) : ¬ Out b i i := by cases b <;> simp [Out]

theorem isUni_xN (h : c + 2 * m + 1 ≤ n) (b : Bool) (ζ : R) (t : Fin n → R) : IsUni (!b) (1 + xN c m b ζ t) := by
  have z (i k) (o : ¬ Out b i k) : xN c m b ζ t i k = 0 := by_contra fun e => by
    obtain ⟨a, rfl⟩ := xN_supp h e; exact o (out_of_in h a)
  refine ⟨fun i k o => ?_, fun i => by simp [z i i (not_out_self b i)]⟩
  have : i ≠ k := by rintro rfl; exact not_out_self _ _ o
  simp [this, z i k fun o' => out_asymm o' o]

theorem unipotentInv_one_add_exchangeNilpotent (h : c + 2 * m + 1 ≤ n) (b : Bool) (ζ : R) (t : Fin n → R) : uinv t (1 + xN c m b ζ t) = 1 + -xN c m b ζ t := by
  have e : triangularAlgebraMul t (uinv t (1 + xN c m b ζ t)) (1 + xN c m b ζ t) = 1 := congrArg El.y ((isUni_xN h b ζ t).uinv t).2.1
  have e' : triangularAlgebraMul t (1 + xN c m b ζ t) (1 + -xN c m b ζ t) = 1 := by
    rw [← neg_one_smul R (xN c m b ζ t), orderMul_add, add_orderMul, add_orderMul, orderMul_smul, orderMul_smul, xN_sq h]; simp
  have := orderMul_assoc t (uinv t (1 + xN c m b ζ t)) (1 + xN c m b ζ t) (1 + -xN c m b ζ t)
  rw [e, e', one_orderMul, orderMul_one] at this
  exact this.symm

theorem uconj_y (h : c + 2 * m + 1 ≤ n) (b : Bool) (ζ : R) (t : Fin n → R) (g : El n R) :
    (unipotentConj t (1 + xN c m b ζ t) g).y = g.y + triangularAlgebraMul t g.y (xN c m b ζ t) - triangularAlgebraMul t (xN c m b ζ t) g.y -
      triangularAlgebraMul t (triangularAlgebraMul t (xN c m b ζ t) g.y) (xN c m b ζ t) := by
  simp only [unipotentConj, groupMul_y_eq_algebraMul, unipotentInv_one_add_exchangeNilpotent h]
  rw [← neg_one_smul R (xN c m b ζ t)]
  simp only [orderMul_add, add_orderMul, smul_orderMul, one_orderMul, orderMul_one]
  simp only [neg_one_smul]; abel

theorem entryWeight_mul_unipotentConj (h : c + 2 * m + 1 ≤ n) (b : Bool) (ζ : R) (t : Fin n → R) (g : El n R) (hg : g.y ∈ tri n R b) (i k) :
    triangleWeight b t i k * (unipotentConj t (1 + xN c m b ζ t) g).y i k = g.y i k + xU c m ζ t * (if InExchangeInterval c m b k then g.y i (exchangeIntervalsFin c m k) else 0)
      - xU c m ζ t * (if InExchangeInterval c m (!b) i then g.y (exchangeIntervalsFin c m i) k else 0)
      - xU c m ζ t * xU c m ζ t * (if InExchangeInterval c m b k then if InExchangeInterval c m (!b) i then g.y (exchangeIntervalsFin c m i) (exchangeIntervalsFin c m k) else 0 else 0) := by
  have e : toWeightedMat b t (unipotentConj t (1 + xN c m b ζ t) g).y = g.y + g.y * (xU c m ζ t • sel c m (!b)) - (xU c m ζ t • sel c m (!b)) * g.y
      - (xU c m ζ t • sel c m (!b)) * g.y * (xU c m ζ t • sel c m (!b)) := by
    rw [← toWeightedMat_xN h, ← toWeightedMat_tri t hg, ← toWeightedMat_omul, ← toWeightedMat_omul, ← toWeightedMat_omul, toWeightedMat_tri t hg, uconj_y h]
    ext i k
    have := congrFun₂ (toWeightedMat_tri t hg) i k
    simp only [toWeightedMat, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply] at *
    linear_combination this
  have := congrFun₂ e i k
  simp only [toWeightedMat, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul, mul_selection_apply h, selection_mul_apply, Bool.not_not] at this
  rw [this]; ring

theorem uconj_zero (h : c + 2 * m + 1 ≤ n) (b : Bool) (ζ : R) (t : Fin n → R) (g : El n R) (i k) (h0 : g.y i k = 0)
    (h1 : InExchangeInterval c m b k → g.y i (exchangeIntervalsFin c m k) = 0) (h2 : InExchangeInterval c m (!b) i → g.y (exchangeIntervalsFin c m i) k = 0)
    (h3 : InExchangeInterval c m b k → InExchangeInterval c m (!b) i → g.y (exchangeIntervalsFin c m i) (exchangeIntervalsFin c m k) = 0) : (unipotentConj t (1 + xN c m b ζ t) g).y i k = 0 := by
  rw [uconj_y h]
  simp only [Matrix.add_apply, Matrix.sub_apply, h0, mul_exchangeNilpotent_apply_eq_zero h b ζ t _ i k h1, exchangeNilpotent_mul_apply_eq_zero h b ζ t _ i k h2,
    mul_exchangeNilpotent_apply_eq_zero h b ζ t _ i k fun a => exchangeNilpotent_mul_apply_eq_zero h b ζ t _ i _ (h3 a)]
  simp


theorem xN_neg (b : Bool) (ζ : R) (t : Fin n → R) : xN c m b (-ζ) t = -xN c m b ζ t := by
  ext i k
  cases b <;> simp only [xN, Bool.false_eq_true, if_false, if_true, Matrix.neg_apply, Matrix.transpose_apply, Matrix.of_apply] <;>
    split_ifs <;> simp

theorem xMat_mem {W : Set (WildPrime F)} (ζ : R) (t : Fin n → R) {v : WildPrime F} (hv : v ∈ W) :
    xMat c m W ζ t v = 1 + xN c m (up v.1) ζ t := by
  simp only [xMat, xN, if_pos hv]
theorem xMat_not {W : Set (WildPrime F)} (ζ : R) (t : Fin n → R) {v : WildPrime F} (hv : v ∉ W) : xMat c m W ζ t v = 1 := by
  simp only [xMat, if_neg hv, add_zero]

end ArtinAllFieldsProofs.TwoFlagLocus.LocusNewCoordinate
