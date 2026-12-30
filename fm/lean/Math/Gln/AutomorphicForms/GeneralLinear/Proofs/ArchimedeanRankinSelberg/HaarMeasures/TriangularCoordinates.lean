import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition

open MeasureTheory Matrix
open scoped ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.BorelSubgroupHaarMeasure
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.GodementJacquet

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev UpperEntryIndex (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

def UnipotentMatrixOfEntries (u : UpperEntryIndex n → 𝕜) : Matrix (Fin n) (Fin n) 𝕜 := of fun a b => if a = b then 1 else if h : a < b then u ⟨(a, b), h⟩ else 0

theorem NM_apply_diag (u : UpperEntryIndex n → 𝕜) (a : Fin n) : UnipotentMatrixOfEntries u a a = 1 := by simp [UnipotentMatrixOfEntries]
theorem NM_apply_of_lt (u : UpperEntryIndex n → 𝕜) {a b : Fin n} (h : a < b) : UnipotentMatrixOfEntries u a b = u ⟨(a, b), h⟩ := by simp [UnipotentMatrixOfEntries, h, h.ne]
theorem NM_apply_eq_zero_of_gt (u : UpperEntryIndex n → 𝕜) {a b : Fin n} (h : b < a) : UnipotentMatrixOfEntries u a b = 0 := by simp [UnipotentMatrixOfEntries, h.ne', not_lt.2 h.le]

theorem gm_val {M : Mx n 𝕜} (h : IsUnit (of M)) : (gm M).val = of M := by
  unfold gm; rw [dif_pos h]; rfl

theorem det_eq_prod_diag_of_upper {P : Matrix (Fin n) (Fin n) 𝕜} (h : ∀ a b, b < a → P a b = 0) : P.det = ∏ i, P i i :=
  Matrix.det_of_upperTriangular (fun a b hab => h a b hab)

theorem nN_val (u : UpperEntryIndex n → 𝕜) : (nN u).val = UnipotentMatrixOfEntries u := by
  unfold nN
  rw [gm_val]; · rfl
  rw [Matrix.isUnit_iff_isUnit_det]
  have : (UnipotentMatrixOfEntries u).det = 1 := by rw [det_eq_prod_diag_of_upper fun a b h => NM_apply_eq_zero_of_gt u h]; simp [NM_apply_diag]
  change IsUnit (UnipotentMatrixOfEntries u).det
  rw [this]; exact isUnit_one

theorem gm_diagonal_val {t : Fin n → 𝕜} (h : ∀ i, t i ≠ 0) : (gm (of.symm (diagonal t))).val = diagonal t := by
  rw [gm_val]; · rfl
  rw [Matrix.isUnit_iff_isUnit_det]
  change IsUnit (diagonal t).det
  rw [det_diagonal]; exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => h i)

theorem upperTriangular_diag_ne_zero {p : GL (Fin n) 𝕜} (h : IsUpperTriangularGL p) (i : Fin n) : p.val i i ≠ 0 := by
  have h1 : IsUnit p.val.det := (Matrix.isUnit_iff_isUnit_det _).1 p.isUnit
  rw [det_eq_prod_diag_of_upper h] at h1
  exact Finset.prod_ne_zero_iff.1 h1.ne_zero i (Finset.mem_univ i)

def TriangularCoordinateMap (u : UpperEntryIndex n → 𝕜) (t : Fin n → 𝕜) : GL (Fin n) 𝕜 := nN u * gm (of.symm (diagonal t))

theorem Ph_val_apply (u : UpperEntryIndex n → 𝕜) {t : Fin n → 𝕜} (h : ∀ i, t i ≠ 0) (a b : Fin n) : (TriangularCoordinateMap u t).val a b = UnipotentMatrixOfEntries u a b * t b := by
  unfold TriangularCoordinateMap; rw [Units.val_mul, nN_val, gm_diagonal_val h, Matrix.mul_diagonal]

theorem upperTriangular_Ph (u : UpperEntryIndex n → 𝕜) (t : Fin n → 𝕜) : IsUpperTriangularGL (TriangularCoordinateMap u t) := by
  intro a b hab
  by_cases h : ∀ i, t i ≠ 0
  · rw [Ph_val_apply u h, NM_apply_eq_zero_of_gt u hab, zero_mul]
  · have : gm (of.symm (diagonal t)) = 1 := by
      unfold gm; rw [dif_neg]
      rw [Matrix.isUnit_iff_isUnit_det]
      change ¬ IsUnit (diagonal t).det
      rw [det_diagonal, isUnit_iff_ne_zero, not_not, Finset.prod_eq_zero_iff]
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact ⟨i, Finset.mem_univ i, hi⟩
    unfold TriangularCoordinateMap; rw [this, mul_one, nN_val, NM_apply_eq_zero_of_gt u hab]

def fL (p : GL (Fin n) 𝕜) (i : UpperEntryIndex n) (u : UpperEntryIndex n → 𝕜) : 𝕜 := (∑ c ∈ Finset.univ.erase i.1.1, p.val i.1.1 c * UnipotentMatrixOfEntries u c i.1.2) / p.val i.1.1 i.1.1
def fR (p : GL (Fin n) 𝕜) (t : Fin n → 𝕜) (i : UpperEntryIndex n) (u : UpperEntryIndex n → 𝕜) : 𝕜 :=
  (∑ c ∈ Finset.univ.erase i.1.2, UnipotentMatrixOfEntries u i.1.1 c * t c * p.val c i.1.2) / (t i.1.2 * p.val i.1.2 i.1.2)

theorem left_eq {p : GL (Fin n) 𝕜} (hp : IsUpperTriangularGL p) (u : UpperEntryIndex n → 𝕜) {t : Fin n → 𝕜} (h : ∀ i, t i ≠ 0) :
    p * TriangularCoordinateMap u t = TriangularCoordinateMap (fun i => p.val i.1.1 i.1.1 / p.val i.1.2 i.1.2 * (u i + fL p i u)) (fun i => p.val i i * t i) := by
  have h' : ∀ i, p.val i i * t i ≠ 0 := fun i => mul_ne_zero (upperTriangular_diag_ne_zero hp i) (h i)
  apply Units.ext; ext a b
  rw [Ph_val_apply _ h', Units.val_mul, Matrix.mul_apply]
  simp only [Ph_val_apply u h, ← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  rcases lt_trichotomy a b with hab | hab | hab
  · rw [NM_apply_of_lt _ hab, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), NM_apply_of_lt _ hab]
    have h1 := upperTriangular_diag_ne_zero hp a
    have h2 := upperTriangular_diag_ne_zero hp b
    simp only [fL]
    field_simp
  · subst hab
    rw [NM_apply_diag, one_mul, Finset.sum_eq_single a, NM_apply_diag, mul_one]
    · intro c _ hc
      rcases lt_or_gt_of_ne hc with h1 | h1
      · rw [hp a c h1, zero_mul]
      · rw [NM_apply_eq_zero_of_gt u h1, mul_zero]
    · simp
  · rw [NM_apply_eq_zero_of_gt _ hab, zero_mul]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : c < a
    · rw [hp a c h1, zero_mul]
    · rw [NM_apply_eq_zero_of_gt u (lt_of_lt_of_le hab (not_lt.1 h1)), mul_zero]

theorem right_eq {p : GL (Fin n) 𝕜} (hp : IsUpperTriangularGL p) (u : UpperEntryIndex n → 𝕜) {t : Fin n → 𝕜} (h : ∀ i, t i ≠ 0) :
    TriangularCoordinateMap u t * p = TriangularCoordinateMap (fun i => u i + fR p t i u) (fun i => p.val i i * t i) := by
  have h' : ∀ i, p.val i i * t i ≠ 0 := fun i => mul_ne_zero (upperTriangular_diag_ne_zero hp i) (h i)
  apply Units.ext; ext a b
  rw [Ph_val_apply _ h', Units.val_mul, Matrix.mul_apply]
  simp only [Ph_val_apply u h]
  rcases lt_trichotomy a b with hab | hab | hab
  · rw [NM_apply_of_lt _ hab, ← Finset.add_sum_erase _ _ (Finset.mem_univ b), NM_apply_of_lt _ hab]
    have h1 := h b
    have h2 := upperTriangular_diag_ne_zero hp b
    simp only [fR]
    field_simp
  · subst hab
    rw [NM_apply_diag, one_mul, Finset.sum_eq_single a, NM_apply_diag, one_mul, mul_comm]
    · intro c _ hc
      rcases lt_or_gt_of_ne hc with h1 | h1
      · rw [NM_apply_eq_zero_of_gt u h1, zero_mul, zero_mul]
      · rw [hp c a h1, mul_zero]
    · simp
  · rw [NM_apply_eq_zero_of_gt _ hab, zero_mul]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : c < a
    · rw [NM_apply_eq_zero_of_gt u h1, zero_mul, zero_mul]
    · rw [hp c b (lt_of_lt_of_le hab (not_lt.1 h1)), mul_zero]

theorem fL_congr_of_eq_on_lower_rows {p : GL (Fin n) 𝕜} (hp : IsUpperTriangularGL p) (i : UpperEntryIndex n) (u v : UpperEntryIndex n → 𝕜) (h : ∀ j : UpperEntryIndex n, i.1.1.val < j.1.1.val → u j = v j) :
    fL p i u = fL p i v := by
  unfold fL; congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hc) with h1 | h1
  · rw [hp _ c h1, zero_mul, zero_mul]
  · congr 1
    rcases lt_trichotomy c i.1.2 with h2 | h2 | h2
    · rw [NM_apply_of_lt _ h2, NM_apply_of_lt _ h2]; exact h _ h1
    · rw [h2, NM_apply_diag, NM_apply_diag]
    · rw [NM_apply_eq_zero_of_gt _ h2, NM_apply_eq_zero_of_gt _ h2]

theorem fR_dep {p : GL (Fin n) 𝕜} (hp : IsUpperTriangularGL p) (t : Fin n → 𝕜) (i : UpperEntryIndex n) (u v : UpperEntryIndex n → 𝕜)
    (h : ∀ j : UpperEntryIndex n, n - i.1.2.val < n - j.1.2.val → u j = v j) : fR p t i u = fR p t i v := by
  unfold fR; congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hc) with h1 | h1
  · congr 2
    rcases lt_trichotomy i.1.1 c with h2 | h2 | h2
    · rw [NM_apply_of_lt _ h2, NM_apply_of_lt _ h2]; refine h _ ?_
      have := i.1.2.isLt
      have : c.val < i.1.2.val := h1
      simp only; omega
    · rw [h2, NM_apply_diag, NM_apply_diag]
    · rw [NM_apply_eq_zero_of_gt _ h2, NM_apply_eq_zero_of_gt _ h2]
  · rw [hp c _ h1, mul_zero, mul_zero]

end GeneralLinearForms.Proofs₂.BorelSubgroupHaarMeasure
