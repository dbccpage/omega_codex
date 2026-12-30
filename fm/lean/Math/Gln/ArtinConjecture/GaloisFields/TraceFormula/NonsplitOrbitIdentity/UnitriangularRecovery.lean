import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Field
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
noncomputable section
namespace ArtinGaloisProofs.IteratedOrbitIntegrability

variable {K : Type} [Field K] {m r : ℕ}

def IsUnitriangularOverField (Y : Matrix (Fin m) (Fin m) K) : Prop := (∀ i, Y i i = 1) ∧ ∀ i k, k < i → Y i k = 0

theorem det_eq_one_of_isUnitriangularOverField {Y : Matrix (Fin m) (Fin m) K} (hY : IsUnitriangularOverField Y) : Y.det = 1 := by
  rw [det_of_isUpperTriangular (by intro i k h; exact hY.2 i k h : Y.BlockTriangular id)]
  simp [hY.1]

theorem isUnitriangularOverField_inv {Y : Matrix (Fin m) (Fin m) K} (hY : IsUnitriangularOverField Y) : IsUnitriangularOverField Y⁻¹ := by
  have hd : IsUnit Y.det := by rw [det_eq_one_of_isUnitriangularOverField hY]; exact isUnit_one
  let _ := Y.invertibleOfIsUnitDet hd
  have hb : Y⁻¹.BlockTriangular id :=
    blockTriangular_inv_of_blockTriangular (by intro i k h; exact hY.2 i k h : Y.BlockTriangular id)
  refine ⟨fun i => ?_, fun i k h => hb h⟩
  have e := congrFun (congrFun (nonsing_inv_mul Y hd) i) i
  rw [mul_apply, Finset.sum_eq_single i] at e
  · rw [hY.1, mul_one, one_apply_eq] at e; exact e
  · intro t _ hti
    rcases lt_or_gt_of_ne hti with h | h
    · rw [hb h, zero_mul]
    · rw [hY.2 t i h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

def cK (off : ℕ) (hm : m = off + r ∧ 0 < r) (k : Fin m) : Fin r := ⟨k.val - off, by have := k.isLt; omega⟩

def InverseCornerFromBlock (a0 off : ℕ) (hm : m = off + r ∧ 0 < r) (δ : K) (T21 : Matrix (Fin m) (Fin r) K) : Matrix (Fin m) (Fin m) K :=
  of fun i k => if i = k then 1 else if a0 ≤ i.val ∧ i < k then T21 i (cK off hm k) / (2 * δ) else 0

def RecoveryNumerator (a0 off : ℕ) (hm : m = off + r ∧ 0 < r) (δ : K) (T11 : Matrix (Fin r) (Fin r) K) : Matrix (Fin r) (Fin m) K :=
  of fun a k => if a0 < k.val then (1 - T11) a (cK off hm k) / (2 * δ) else 0

def RecoveredUpperBlock (a0 off : ℕ) (hm : m = off + r ∧ 0 < r) (δ : K) (T11 : Matrix (Fin r) (Fin r) K) (T21 : Matrix (Fin m) (Fin r) K) :
    Matrix (Fin r) (Fin m) K :=
  RecoveryNumerator a0 off hm δ T11 * (InverseCornerFromBlock a0 off hm δ T21).adjugate

def ConjugateTraceCorrection (σ : K ≃+* K) (a0 : ℕ) (Ym : Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  of fun i k => if a0 ≤ i.val ∧ a0 ≤ k.val then σ (Ym i k) + Ym i k - 2 * (1 : Matrix (Fin m) (Fin m) K) i k else 0

def RecoveredUnitriangular (σ : K ≃+* K) (a0 off : ℕ) (hm : m = off + r ∧ 0 < r) (δ : K) (T11 : Matrix (Fin r) (Fin r) K)
    (T21 : Matrix (Fin m) (Fin r) K) (T22 : Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  (1 + (2:K)⁻¹ • ConjugateTraceCorrection σ a0 (InverseCornerFromBlock a0 off hm δ T21).adjugate) *
    ((2:K)⁻¹ • (T22 - T21 * (RecoveredUpperBlock a0 off hm δ T11 T21).map σ + 1)).adjugate

theorem recov (σ : K ≃+* K) (a0 off L : ℕ) (hm : m = off + r ∧ 0 < r) (hA : a0 + 1 = off + L)
    (δ : K) (hδ : δ ≠ 0) (h2 : (2:K) ≠ 0)
    (T11 : Matrix (Fin r) (Fin r) K) (T21 : Matrix (Fin m) (Fin r) K) (T22 : Matrix (Fin m) (Fin m) K)
    (Y : Matrix (Fin m) (Fin m) K) (W : Matrix (Fin m) (Fin r) K) (Z : Matrix (Fin r) (Fin m) K)
    (E2 : Matrix (Fin m) (Fin r) K)
    (hY : IsUnitriangularOverField Y) (hYσ : ∀ i k, i ≠ k → ¬ (a0 ≤ i.val ∧ a0 ≤ k.val) → σ (Y i k) = - Y i k)
    (hW1 : ∀ t c, a0 < t.val → W t c = 0)
    (hW2 : ∀ (t : Fin m) (c : Fin r), t.val = a0 → L ≤ c.val → W t c = 0)
    (hZ : ∀ a (t : Fin m), t.val ≤ a0 → Z a t = 0)
    (hE : ∀ t c, E2 t c = if t.val = off + c.val ∧ L ≤ c.val then 2 * δ else 0)
    (e1 : T11 + Z * T21 = 1) (e2 : Y * T21 = E2 - 2 • W) (e3 : Y * (T22 - T21 * Z.map σ) = Y.map σ) :
    RecoveredUpperBlock a0 off hm δ T11 T21 = Z ∧ RecoveredUnitriangular σ a0 off hm δ T11 T21 T22 = Y := by
  have h2d : (2:K) * δ ≠ 0 := mul_ne_zero h2 hδ
  have hd : IsUnit Y.det := by rw [det_eq_one_of_isUnitriangularOverField hY]; exact isUnit_one
  set P := Y⁻¹ with hPdef
  have hP : IsUnitriangularOverField P := isUnitriangularOverField_inv hY
  have hPY : P * Y = 1 := nonsing_inv_mul Y hd
  have hYP : Y * P = 1 := mul_nonsing_inv Y hd
  have S2 : T21 = P * (E2 - 2 • W) := by
    rw [← e2, ← Matrix.mul_assoc, hPY, Matrix.one_mul]
  have hEW : ∀ t : Fin m, a0 ≤ t.val → ∀ k : Fin m, a0 < k.val →
      (E2 - 2 • W) t (cK off hm k) = if t = k then 2 * δ else 0 := by
    intro t ht k hk
    rw [Matrix.sub_apply, Matrix.smul_apply, hE]
    have hc : (cK off hm k).val = k.val - off := rfl
    have hW0 : W t (cK off hm k) = 0 := by
      rcases Nat.lt_or_eq_of_le ht with h | h
      · exact hW1 _ _ h
      · exact hW2 _ _ h.symm (by rw [hc]; omega)
    rw [hW0, smul_zero, sub_zero]
    by_cases htk : t = k
    · subst htk; rw [if_pos ⟨by rw [hc]; omega, by rw [hc]; omega⟩, if_pos rfl]
    · rw [if_neg (fun hh => htk (Fin.ext (by rw [hc] at hh; omega))), if_neg htk]
  have S3 : ∀ i k : Fin m, a0 ≤ i.val → a0 < k.val → T21 i (cK off hm k) = 2 * δ * P i k := by
    intro i k hi hk
    rw [S2, Matrix.mul_apply, Finset.sum_eq_single k]
    · rw [hEW k (by omega) k hk, if_pos rfl, mul_comm]
    · intro t _ htk
      by_cases hti : t < i
      · rw [hP.2 i t hti, zero_mul]
      · rw [hEW t (by have := Fin.not_lt.1 hti; rw [Fin.le_def] at this; omega) k hk, if_neg htk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  have S4 : ∀ i k : Fin m, a0 ≤ i.val → InverseCornerFromBlock a0 off hm δ T21 i k = P i k := by
    intro i k hi
    simp only [InverseCornerFromBlock, of_apply]
    by_cases hik : i = k
    · subst hik; rw [if_pos rfl, hP.1]
    rw [if_neg hik]
    by_cases hlt : i < k
    · rw [if_pos ⟨hi, hlt⟩, S3 i k hi (by rw [Fin.lt_def] at hlt; omega), mul_div_cancel_left₀ _ h2d]
    · rw [if_neg (fun h => hlt h.2), hP.2 i k (lt_of_le_of_ne (Fin.not_lt.1 hlt) (Ne.symm hik))]
  have S4' : ∀ i k : Fin m, i.val < a0 → InverseCornerFromBlock a0 off hm δ T21 i k = (1 : Matrix (Fin m) (Fin m) K) i k := by
    intro i k hi
    simp only [InverseCornerFromBlock, of_apply, one_apply]
    by_cases hik : i = k
    · rw [if_pos hik, if_pos hik]
    · rw [if_neg hik, if_neg hik, if_neg (fun h => absurd h.1 (by omega))]
  have hPm : IsUnitriangularOverField (InverseCornerFromBlock a0 off hm δ T21) := by
    refine ⟨fun i => by simp [InverseCornerFromBlock], fun i k hki => ?_⟩
    simp only [InverseCornerFromBlock, of_apply]
    rw [if_neg (ne_of_gt hki), if_neg (fun h => lt_asymm h.2 hki)]
  set mY : Matrix (Fin m) (Fin m) K :=
    of fun i k => if a0 ≤ i.val then Y i k else (1 : Matrix (Fin m) (Fin m) K) i k with hmY
  have S5 : mY * InverseCornerFromBlock a0 off hm δ T21 = 1 := by
    ext i k
    rw [mul_apply]
    by_cases hi : a0 ≤ i.val
    · have : ∀ t, mY i t * InverseCornerFromBlock a0 off hm δ T21 t k = Y i t * P t k := by
        intro t
        simp only [hmY, of_apply, if_pos hi]
        by_cases hti : t < i
        · rw [hY.2 i t hti, zero_mul, zero_mul]
        · rw [S4 t k (by have := Fin.not_lt.1 hti; rw [Fin.le_def] at this; omega)]
      simp only [this]
      rw [← mul_apply, hYP]
    · have : ∀ t, mY i t * InverseCornerFromBlock a0 off hm δ T21 t k =
          (1 : Matrix (Fin m) (Fin m) K) i t * (1 : Matrix (Fin m) (Fin m) K) t k := by
        intro t
        simp only [hmY, of_apply, if_neg hi]
        by_cases hti : i = t
        · subst hti; rw [S4' i k (by omega)]
        · rw [one_apply_ne hti, zero_mul, zero_mul]
      simp only [this]
      rw [← mul_apply, Matrix.one_mul]
  have hdetPm : (InverseCornerFromBlock a0 off hm δ T21).det = 1 := det_eq_one_of_isUnitriangularOverField hPm
  have S5' : (InverseCornerFromBlock a0 off hm δ T21).adjugate = mY := by
    have h1 : (InverseCornerFromBlock a0 off hm δ T21)⁻¹ = mY := inv_eq_left_inv S5
    rw [← h1, inv_def, hdetPm, Ring.inverse_one, one_smul]
  have e1' : Z * T21 = 1 - T11 := by rw [← e1]; abel
  have ZP0 : ∀ a (s : Fin m), s.val ≤ a0 → (Z * P) a s = 0 := by
    intro a s hs
    rw [mul_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : t.val ≤ a0
    · rw [hZ a t ht, zero_mul]
    · rw [hP.2 t s (by rw [Fin.lt_def]; omega), mul_zero]
  have hQf : RecoveryNumerator a0 off hm δ T11 = Z * P := by
    ext a k
    simp only [RecoveryNumerator, of_apply]
    by_cases hk : a0 < k.val
    · rw [if_pos hk, ← e1', mul_apply, mul_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : t.val ≤ a0
      · rw [hZ a t ht, zero_mul, zero_mul, zero_div]
      · rw [S3 t k (by omega) hk, mul_div_assoc, mul_div_cancel_left₀ _ h2d]
    · rw [if_neg hk, ZP0 a k (by omega)]
  have hZr : RecoveredUpperBlock a0 off hm δ T11 T21 = Z := by
    unfold RecoveredUpperBlock
    rw [hQf, S5']
    have : Z * P * mY = Z * P * Y := by
      ext a d
      rw [mul_apply, mul_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : a0 ≤ s.val
      · simp only [hmY, of_apply, if_pos hs]
      · rw [ZP0 a s (by omega), zero_mul, zero_mul]
    rw [this, Matrix.mul_assoc, hPY, Matrix.mul_one]
  have hCm : ConjugateTraceCorrection σ a0 (InverseCornerFromBlock a0 off hm δ T21).adjugate =
      Y.map σ + Y - (2:K) • (1 : Matrix (Fin m) (Fin m) K) := by
    rw [S5']
    ext i k
    simp only [ConjugateTraceCorrection, of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hik : a0 ≤ i.val ∧ a0 ≤ k.val
    · rw [if_pos hik]; simp only [hmY, of_apply, if_pos hik.1]
    · rw [if_neg hik]
      by_cases he : i = k
      · subst he; rw [hY.1, map_one, one_apply_eq]; norm_num
      · rw [hYσ i k he hik, one_apply_ne he]; ring
  set R := T22 - T21 * Z.map σ with hR
  have S8 : Y * ((2:K)⁻¹ • (R + 1)) =
      1 + (2:K)⁻¹ • (Y.map σ + Y - (2:K) • (1 : Matrix (Fin m) (Fin m) K)) := by
    rw [Matrix.mul_smul, Matrix.mul_add, e3, Matrix.mul_one, smul_sub, smul_smul, inv_mul_cancel₀ h2, one_smul]
    abel
  have hD : IsUnitriangularOverField (1 + (2:K)⁻¹ • (Y.map σ + Y - (2:K) • (1 : Matrix (Fin m) (Fin m) K))) := by
    refine ⟨fun i => ?_, fun i k hki => ?_⟩
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, one_apply_eq, hY.1,
        map_one, smul_eq_mul]; norm_num
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply,
        one_apply_ne (ne_of_gt hki), hY.2 i k hki, map_zero, smul_eq_mul]; ring
  set N := (2:K)⁻¹ • (R + 1) with hN
  have hdN : N.det = 1 := by
    have := congrArg Matrix.det S8
    rw [det_mul, det_eq_one_of_isUnitriangularOverField hY, one_mul, det_eq_one_of_isUnitriangularOverField hD] at this; exact this
  have hNadj : N.adjugate = N⁻¹ := by rw [inv_def, hdN, Ring.inverse_one, one_smul]
  have hYr : RecoveredUnitriangular σ a0 off hm δ T11 T21 T22 = Y := by
    unfold RecoveredUnitriangular
    rw [hZr, hCm, ← hR, ← hN, ← S8, hNadj, Matrix.mul_assoc, mul_nonsing_inv N (by rw [hdN]; exact isUnit_one),
      Matrix.mul_one]
  exact ⟨hZr, hYr⟩

end ArtinGaloisProofs.IteratedOrbitIntegrability
