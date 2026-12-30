import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalSupport.UltrametricBounds
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IwasawaCoordinateBounds
open ArtinGaloisProofs.EntryBoundsBallVolumes

variable {x : LocalCorrespondence.LF} {r t : ℕ}

theorem mul_apply_inl_eq_zero {γ : Type*} {X : Matrix (Fin t ⊕ Fin r) (Fin r) x.K} (hXl : ∀ i j, X (Sum.inl i) j = 0)
    (A : Matrix (Fin r) γ x.K) (i : Fin t) (j : γ) : (X * A) (Sum.inl i) j = 0 := by
  simp [Matrix.mul_apply, hXl]

theorem mul_apply_inr_eq_mul {γ : Type*} {X : Matrix (Fin t ⊕ Fin r) (Fin r) x.K} {d : x.K}
    (hXr : ∀ c j, X (Sum.inr c) j = if c = j then d else 0)
    (A : Matrix (Fin r) γ x.K) (c : Fin r) (j : γ) : (X * A) (Sum.inr c) j = d * A c j := by
  simp [Matrix.mul_apply, hXr, ite_mul]

theorem mul_apply_inr_eq_submatrix_mul {γ : Type*} {Y : Matrix (Fin t ⊕ Fin r) (Fin t ⊕ Fin r) x.K} (hY : ∀ i j, Y (Sum.inr i) (Sum.inl j) = 0)
    (B : Matrix (Fin t ⊕ Fin r) γ x.K) (i : Fin r) (j : γ) :
    (Y * B) (Sum.inr i) j = (Y.submatrix Sum.inr Sum.inr * B.submatrix Sum.inr id) i j := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, hY]

theorem solve {T L a : Matrix (Fin r) (Fin r) x.K} {c : x.K} {P : ℝ} (hP : 1 ≤ P) (e : T * L = c • a)
    (hT : T.det = 1) (hc : c ≠ 0) (hcP : ‖c‖ ≤ P) (hcP' : ‖c‖⁻¹ ≤ P) (ha : EB a P) (had : a.det ≠ 0)
    (had' : ‖a.det‖⁻¹ ≤ P) (hL : EB L (P ^ 2)) :
    IsUnit L.det ∧ EB L⁻¹ (P ^ (3 * r + 1)) ∧ EB T (P ^ (3 * r + 3)) := by
  have hdet : L.det = c ^ r * a.det := by
    have := congrArg det e
    rw [det_mul, hT, one_mul, det_smul, Fintype.card_fin] at this
    exact this
  have hLu : IsUnit L.det := by
    rw [hdet]; exact isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ hc) had)
  have hP0 : (0 : ℝ) ≤ P := zero_le_one.trans hP
  have hD : ‖L.det‖⁻¹ ≤ P ^ (r + 1) := by
    rw [hdet, norm_mul, norm_pow, mul_inv, ← inv_pow, pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 (norm_nonneg _)) hcP' r) had' (inv_nonneg.2 (norm_nonneg _))
      (pow_nonneg hP0 _)
  have hLi : EB L⁻¹ (P ^ (3 * r + 1)) := by
    have := inv_bd hL (one_le_pow₀ hP) hD
    rw [Fintype.card_fin, ← pow_mul, ← pow_add] at this
    exact this.mono (le_of_eq (by ring_nf))
  refine ⟨hLu, hLi, ?_⟩
  have hT' : T = (c • a) * L⁻¹ := by rw [← e, Matrix.mul_assoc, mul_nonsing_inv _ hLu, Matrix.mul_one]
  have hca : EB (c • a) (P ^ 2) := fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, sq]
    exact mul_le_mul hcP (ha i j) (norm_nonneg _) hP0
  rw [hT']
  have := HasEntryNormBound.hasEntryNormBound_mul_pow_add hca hLi hP0
  exact this.mono (le_of_eq (by ring_nf))

theorem blocks {d : x.K} (hd : d ≠ 0) {P : ℝ} (hP : 1 ≤ P) (hdP : ‖d‖ ≤ P) (hdP' : ‖d‖⁻¹ ≤ P)
    {a₁ a₂ : Matrix (Fin r) (Fin r) x.K} (ha₁ : EB a₁ P) (ha₂ : EB a₂ P) (hd₁ : a₁.det ≠ 0) (hd₂ : a₂.det ≠ 0)
    (hd₁' : ‖a₁.det‖⁻¹ ≤ P) (hd₂' : ‖a₂.det‖⁻¹ ≤ P)
    {X : Matrix (Fin t ⊕ Fin r) (Fin r) x.K} (hXl : ∀ i j, X (Sum.inl i) j = 0)
    (hXr : ∀ c j, X (Sum.inr c) j = if c = j then d else 0)
    {Y₁ Y₂ : Matrix (Fin t ⊕ Fin r) (Fin t ⊕ Fin r) x.K} (hY₁ : ∀ i j, Y₁ (Sum.inr i) (Sum.inl j) = 0)
    (hY₂ : ∀ i j, Y₂ (Sum.inr i) (Sum.inl j) = 0) (hY₂l : ∀ i j, Y₂ (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0)
    (hT₁ : (Y₁.submatrix Sum.inr Sum.inr).det = 1) (hT₂ : (Y₂.submatrix Sum.inr Sum.inr).det = 1)
    {w₁ w₂ : Matrix (Fin r) (Fin t ⊕ Fin r) x.K}
    {M21 N21 : Matrix (Fin t ⊕ Fin r) (Fin r) x.K} {M22 N22 : Matrix (Fin t ⊕ Fin r) (Fin t ⊕ Fin r) x.K}
    (hM21 : EB M21 (P ^ 2)) (hM22 : EB M22 (P ^ 2)) (hN21 : EB N21 (P ^ 2)) (hN22 : EB N22 (P ^ 2))
    (e1 : Y₁ * M21 = X * a₂) (e2 : Y₁ * M22 = X * w₂ + Y₂) (e3 : Y₂ * N21 = -(X * a₁))
    (e4 : Y₂ * N22 = Y₁ - X * w₁) :
    EB Y₁ (P ^ (3 * r + 8)) ∧ EB Y₂ (P ^ (3 * r + 8)) ∧ EB w₁ (P ^ (3 * r + 8)) ∧ EB w₂ (P ^ (3 * r + 8)) := by
  have hP0 : (0 : ℝ) ≤ P := zero_le_one.trans hP
  have s1 : Y₁.submatrix Sum.inr Sum.inr * M21.submatrix Sum.inr id = d • a₂ := by
    refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun e1 (Sum.inr i)) j
    rw [mul_apply_inr_eq_submatrix_mul hY₁, mul_apply_inr_eq_mul hXr] at this
    rw [this, Matrix.smul_apply, smul_eq_mul]
  obtain ⟨-, -, bT₁⟩ := solve hP s1 hT₁ hd hdP hdP' ha₂ hd₂ hd₂' (fun i j => hM21 _ _)
  have s2 : Y₂.submatrix Sum.inr Sum.inr * N21.submatrix Sum.inr id = (-d) • a₁ := by
    refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun e3 (Sum.inr i)) j
    rw [mul_apply_inr_eq_submatrix_mul hY₂, Matrix.neg_apply, mul_apply_inr_eq_mul hXr] at this
    rw [this, Matrix.smul_apply, smul_eq_mul, neg_mul]
  obtain ⟨hL₂, bL₂, bT₂⟩ := solve hP s2 hT₂ (neg_ne_zero.2 hd) (by rwa [norm_neg]) (by rwa [norm_neg]) ha₁ hd₁ hd₁'
    (fun i j => hN21 _ _)
  have s3 : Y₂.submatrix Sum.inl Sum.inr * N21.submatrix Sum.inr id = -(N21.submatrix Sum.inl id) := by
    refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun e3 (Sum.inl i)) j
    rw [Matrix.neg_apply, mul_apply_inl_eq_zero hXl, neg_zero, Matrix.mul_apply, Fintype.sum_sum_type] at this
    simp only [hY₂l, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    rw [Matrix.neg_apply, Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, id]
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact this
  have bB₂ : EB (Y₂.submatrix Sum.inl Sum.inr) (P ^ (3 * r + 3)) := by
    have hB : Y₂.submatrix Sum.inl Sum.inr = -(N21.submatrix Sum.inl id) * (N21.submatrix Sum.inr id)⁻¹ := by
      rw [← s3, Matrix.mul_assoc, mul_nonsing_inv _ hL₂, Matrix.mul_one]
    rw [hB]
    have h1 : EB (-(N21.submatrix Sum.inl id)) (P ^ 2) := fun i j => by rw [Matrix.neg_apply, norm_neg]; exact hN21 _ _
    exact (HasEntryNormBound.hasEntryNormBound_mul_pow_add h1 bL₂ hP0).mono (le_of_eq (by ring_nf))
  have bY₂ : EB Y₂ (P ^ (3 * r + 3)) := by
    rintro (i | i) (j | j)
    · rw [hY₂l]; split_ifs <;> simp [one_le_pow₀ hP, pow_nonneg hP0]
    · exact bB₂ i j
    · rw [hY₂]; simp [pow_nonneg hP0]
    · exact bT₂ i j
  have bE : EB (Y₂ * N22) (P ^ (3 * r + 5)) := (HasEntryNormBound.hasEntryNormBound_mul_pow_add bY₂ hN22 hP0).mono (le_of_eq (by ring_nf))
  have bY₁ : EB Y₁ (P ^ (3 * r + 5)) := by
    rintro (i | i) (j | j)
    · have := congrFun (congrFun e4 (Sum.inl i)) (Sum.inl j)
      rw [Matrix.sub_apply, mul_apply_inl_eq_zero hXl, sub_zero] at this
      rw [← this]; exact bE _ _
    · have := congrFun (congrFun e4 (Sum.inl i)) (Sum.inr j)
      rw [Matrix.sub_apply, mul_apply_inl_eq_zero hXl, sub_zero] at this
      rw [← this]; exact bE _ _
    · rw [hY₁]; simp [pow_nonneg hP0]
    · exact (bT₁ i j).trans (pow_le_pow_right₀ hP (by omega))
  have bw₁ : EB w₁ (P ^ (3 * r + 6)) := fun i j => by
    have := congrFun (congrFun e4 (Sum.inr i)) j
    rw [Matrix.sub_apply, mul_apply_inr_eq_mul hXr] at this
    have hw : w₁ i j = d⁻¹ * (Y₁ (Sum.inr i) j - (Y₂ * N22) (Sum.inr i) j) := by
      rw [this]; field_simp; ring
    rw [hw, norm_mul, norm_inv, pow_succ']
    exact mul_le_mul hdP' (norm_sub_le_of_norm_le (bY₁ _ _) (bE _ _)) (norm_nonneg _) hP0
  have bYM : EB (Y₁ * M22) (P ^ (3 * r + 7)) := (HasEntryNormBound.hasEntryNormBound_mul_pow_add bY₁ hM22 hP0).mono (le_of_eq (by ring_nf))
  have bw₂ : EB w₂ (P ^ (3 * r + 8)) := fun i j => by
    have := congrFun (congrFun e2 (Sum.inr i)) j
    rw [Matrix.add_apply, mul_apply_inr_eq_mul hXr] at this
    have hw : w₂ i j = d⁻¹ * ((Y₁ * M22) (Sum.inr i) j - Y₂ (Sum.inr i) j) := by
      rw [this]; field_simp; ring
    rw [hw, norm_mul, norm_inv, pow_succ']
    exact mul_le_mul hdP' (norm_sub_le_of_norm_le (bYM _ _) ((bY₂ _ _).trans (pow_le_pow_right₀ hP (by omega))))
      (norm_nonneg _) hP0
  exact ⟨HasEntryNormBound.up bY₁ (by omega) hP, HasEntryNormBound.up bY₂ (by omega) hP, HasEntryNormBound.up bw₁ (by omega) hP, bw₂⟩

end ArtinGaloisProofs.IwasawaCoordinateBounds
