import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalOrbitalIntegral.LocalConstancy
set_option autoImplicit false
set_option linter.unusedSectionVars false
open ArtinGalois.EllipticWhittakerLocal Matrix MeasureTheory Topology
noncomputable section
namespace ArtinGaloisProofs.SplitLocalKernelBlocks
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G) (n r : ℕ)

theorem det_upperLeftBlockEmbed (hr : r ≤ n) (a : Matrix (Fin r) (Fin r) Q.x.K) :
    (upperLeftBlockEmbed n a : Matrix (Fin n) (Fin n) Q.x.K).det = a.det := by
  let e : Fin r ⊕ Fin (n - r) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  have h : (upperLeftBlockEmbed n a : Matrix (Fin n) (Fin n) Q.x.K).submatrix e e = Matrix.fromBlocks a 0 0 1 := by
    ext (i | i) (j | j)
    · simp [e, upperLeftBlockEmbed, Matrix.fromBlocks]
    · simp only [e, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [upperLeftBlockEmbed_apply_of_not_lt Q n r a _ _ (by simp), if_neg (by simp [Fin.ext_iff]; omega)]
    · simp only [e, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [upperLeftBlockEmbed_apply_of_not_lt Q n r a _ _ (by simp), if_neg (by simp [Fin.ext_iff]; omega)]
    · simp only [e, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      rw [upperLeftBlockEmbed_apply_of_not_lt Q n r a _ _ (by simp)]
      simp [Fin.ext_iff]
  rw [← Matrix.det_submatrix_equiv_self e, h, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

theorem det_splitLocalYElement (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF : QL.OffBlockIndex n r → Q.x.K) : (Q.splitLocalYElement n r bM bF).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    unfold QS.splitLocalYElement; simp
  · intro i j hij
    simp only [id] at hij
    unfold QS.splitLocalYElement; simp only [Matrix.of_apply]
    rw [if_neg (ne_of_gt hij), dif_neg (fun h => absurd h.1 (not_lt.2 hij.le))]

theorem norm_det_s0 (hr : 2 * r < n) : ‖(blockSwapMatrix (K := Q.x.K) n r).det‖ = 1 := by
  have h := congrArg Matrix.det (s0_sq (K := Q.x.K) n r hr)
  rw [Matrix.det_mul, Matrix.det_one] at h
  have h2 : ‖(blockSwapMatrix (K := Q.x.K) n r).det‖ * ‖(blockSwapMatrix (K := Q.x.K) n r).det‖ = 1 := by rw [← norm_mul, h, norm_one]
  nlinarith [norm_nonneg (blockSwapMatrix (K := Q.x.K) n r).det]

theorem norm_det_g (hr : 2 * r < n) (a₁ a₂ : Q.x.G r) (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF bF' : QL.OffBlockIndex n r → Q.x.K) :
    ‖((upperLeftBlockEmbed n a₁.val * Q.splitLocalYElement n r bM bF)⁻¹ * blockSwapMatrix (K := Q.x.K) n r * (upperLeftBlockEmbed n a₂.val * Q.splitLocalYElement n r 0 bF')).det‖ =
      ‖a₂.val.det‖ / ‖a₁.val.det‖ := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_mul, Matrix.det_mul, det_upperLeftBlockEmbed Q n r (by omega),
    det_upperLeftBlockEmbed Q n r (by omega), det_splitLocalYElement, det_splitLocalYElement, mul_one, mul_one, Ring.inverse_eq_inv', norm_mul, norm_mul,
    norm_det_s0 Q n r hr, mul_one, norm_inv, div_eq_mul_inv, mul_comm]
theorem Z_bounds (Z W A B T δ Dd C₁ : ℝ) (k r n : ℕ) (hn : n = k + 2 * r) (hk : 1 ≤ k) (hZ : 0 < Z)
    (hW : W * Z = 1) (hA : 0 < A) (hB : 0 < B) (hT : A * B = T) (hδ : 0 < δ) (hC₁ : 0 < C₁)
    (h1 : Z ^ r * B ≤ C₁) (h2 : W ^ r * A ≤ C₁) (h3 : δ ≤ Z ^ n * B / A) (h4 : Z ^ n * B / A ≤ Dd) :
    min 1 (δ * T / C₁ ^ 2) ≤ Z ∧ Z ≤ max 1 (Dd * C₁ ^ 2 / T) := by
  have hTp : 0 < T := hT ▸ mul_pos hA hB
  have hZr : 0 < Z ^ r := pow_pos hZ r
  have hZk : 0 < Z ^ k := pow_pos hZ k
  have hZn : Z ^ n = Z ^ k * (Z ^ r) ^ 2 := by rw [hn, pow_add, ← pow_mul, mul_comm r 2, pow_mul]
  have h3' : δ * A ≤ Z ^ n * B := by rwa [le_div_iff₀ hA] at h3
  have h4' : Z ^ n * B ≤ Dd * A := by rwa [div_le_iff₀ hA] at h4
  have hAZ : A ≤ Z ^ r * C₁ := by
    have : A = Z ^ r * (W ^ r * A) := by rw [← mul_assoc, ← mul_pow, mul_comm Z W, hW, one_pow, one_mul]
    rw [this]; exact mul_le_mul_of_nonneg_left h2 hZr.le
  constructor
  · have key : δ * T ≤ Z ^ k * C₁ ^ 2 := by
      calc δ * T = (δ * A) * B := by rw [← hT]; ring
        _ ≤ (Z ^ n * B) * B := mul_le_mul_of_nonneg_right h3' hB.le
        _ = Z ^ k * (Z ^ r * B) ^ 2 := by rw [hZn]; ring
        _ ≤ Z ^ k * C₁ ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ hZk.le
            exact pow_le_pow_left₀ (mul_nonneg hZr.le hB.le) h1 2
    have hk2 : δ * T / C₁ ^ 2 ≤ Z ^ k := by rw [div_le_iff₀ (by positivity)]; exact key
    by_cases hZ1 : 1 ≤ Z
    · exact (min_le_left _ _).trans hZ1
    · have : Z ^ k ≤ Z := by
        calc Z ^ k ≤ Z ^ 1 := pow_le_pow_of_le_one hZ.le (le_of_lt (not_le.1 hZ1)) hk
          _ = Z := pow_one Z
      exact (min_le_right _ _).trans (hk2.trans this)
  · have key : Z ^ k * T ≤ Dd * C₁ ^ 2 := by
      have e1 : Z ^ n * T ≤ Dd * A * A := by
        calc Z ^ n * T = (Z ^ n * B) * A := by rw [← hT]; ring
          _ ≤ (Dd * A) * A := mul_le_mul_of_nonneg_right h4' hA.le
      have hDd : 0 ≤ Dd := by
        have : 0 ≤ Z ^ n * B / A := div_nonneg (mul_nonneg (pow_pos hZ n).le hB.le) hA.le
        linarith
      have e2 : Dd * A * A ≤ Dd * (Z ^ r * C₁) * (Z ^ r * C₁) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hAZ hDd) hAZ hA.le (mul_nonneg hDd (mul_nonneg hZr.le hC₁.le))
      have e3 : (Z ^ r) ^ 2 * (Z ^ k * T) ≤ (Z ^ r) ^ 2 * (Dd * C₁ ^ 2) := by
        have := e1.trans e2
        rw [hZn] at this
        nlinarith [this]
      exact le_of_mul_le_mul_left e3 (by positivity)
    have hk2 : Z ^ k ≤ Dd * C₁ ^ 2 / T := by rw [le_div_iff₀ hTp]; exact key
    by_cases hZ1 : Z ≤ 1
    · exact hZ1.trans (le_max_left _ _)
    · have : Z ≤ Z ^ k := by
        calc Z = Z ^ 1 := (pow_one Z).symm
          _ ≤ Z ^ k := pow_le_pow_right₀ (le_of_lt (not_le.1 hZ1)) hk
      exact (this.trans hk2).trans (le_max_right _ _)
theorem det_bounds_C {K : Type} [NormedField K] {n : ℕ} (C : Set (Matrix (Fin n) (Fin n) K)) (hC : IsCompact C)
    (hu : ∀ s ∈ C, IsUnit s.det) : ∃ δ Dd : ℝ, 0 < δ ∧ ∀ s ∈ C, δ ≤ ‖s.det‖ ∧ ‖s.det‖ ≤ Dd := by
  have hc : ContinuousOn (fun s : Matrix (Fin n) (Fin n) K => ‖s.det‖) C :=
    (continuous_id.matrix_det.norm).continuousOn
  by_cases hne : C.Nonempty
  · obtain ⟨s₀, hs₀, hmin⟩ := hC.exists_isMinOn hne hc
    obtain ⟨s₁, hs₁, hmax⟩ := hC.exists_isMaxOn hne hc
    exact ⟨‖s₀.det‖, ‖s₁.det‖, norm_pos_iff.2 (hu s₀ hs₀).ne_zero, fun s hs => ⟨hmin hs, hmax hs⟩⟩
  · exact ⟨1, 0, one_pos, fun s hs => absurd ⟨s, hs⟩ hne⟩

theorem inv_entry_bound {K : Type} [NormedField K] {r : ℕ} (a : GL (Fin r) K) (E lo : ℝ) (hE : 1 ≤ E) (hlo : 0 < lo)
    (ha : ∀ i j, ‖a.val i j‖ ≤ E) (hd : lo ≤ ‖a.val.det‖) (i j : Fin r) :
    ‖(a⁻¹).val i j‖ ≤ (r.factorial : ℝ) * E ^ r / lo := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', norm_inv,
    Matrix.adjugate_apply]
  have hadj : ‖(a.val.updateRow j (Pi.single i 1)).det‖ ≤ (r.factorial : ℝ) * E ^ r := by
    apply det_norm_le
    intro b c
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; split_ifs <;> simp [hE, zero_le_one.trans hE]
    · exact ha _ _
  have hdp : 0 < ‖a.val.det‖ := hlo.trans_le hd
  rw [inv_mul_eq_div, div_le_div_iff₀ hdp hlo]
  calc ‖(a.val.updateRow j (Pi.single i 1)).det‖ * lo ≤ ((r.factorial : ℝ) * E ^ r) * lo :=
        mul_le_mul_of_nonneg_right hadj hlo.le
    _ ≤ ((r.factorial : ℝ) * E ^ r) * ‖a.val.det‖ :=
        mul_le_mul_of_nonneg_left hd (by positivity)
end ArtinGaloisProofs.SplitLocalKernelBlocks
