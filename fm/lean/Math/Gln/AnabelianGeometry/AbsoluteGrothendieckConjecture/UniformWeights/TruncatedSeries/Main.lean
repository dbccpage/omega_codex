import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TruncatedSeries.Centralizer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJetStatements

namespace AbsoluteGrothendieck.UniformWeights.TruncatedSeries
open AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.UniformWeights AbsoluteGrothendieck.SenOperatorRankOne.Arch
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def wordMatrixToEnd {R n : ℕ} (Θ : W0 R n → W0 R n → ℂ_[p]) : Module.End ℂ_[p] (truncatedWordSeries p R n) where
  toFun y := infiniteMatrixMulVec p Θ y
  map_add' x y := app_add p Θ x y
  map_smul' a x := app_smul p Θ a x

variable {p}

theorem isAugmentedDerivation_wordMatrixToEnd {R n : ℕ} {Θ : W0 R n → W0 R n → ℂ_[p]} (h : IsDerivationWithoutConstantTerm p Θ) : isAugmentedDerivation₂ (wordMatrixToEnd p Θ) :=
  ⟨fun x y => h.1 x y, fun y => h.2 y⟩

variable {R n : ℕ} {D : Module.End ℂ_[p] (truncatedWordSeries p R n)}

def isIntegrallyDiagonalizableMod (T : truncatedWordSeries p R n → truncatedWordSeries p R n) (j : ℕ) : Prop :=
  ∃ (m : ℕ) (e : Fin m → truncatedWordSeries p R n) (k : Fin m → ℤ),
    (∀ (l : Fin m) (w : W0 R n), w.1.length < j → wordCoeff₂ (T (e l)) w = (k l : ℂ_[p]) * wordCoeff₂ (e l) w) ∧
    ∀ v : truncatedWordSeries p R n, ∃ t : Fin m → ℂ_[p], ∀ w : W0 R n, w.1.length < j →
      wordCoeff₂ v w = ∑ l : Fin m, t l * wordCoeff₂ (e l) w

theorem isSpannedByEigenvectors_of_isIntegrallyDiagonalizableMod (h : isIntegrallyDiagonalizableMod D (n + 1)) : isSpannedByEigenvectors D := by
  obtain ⟨m, e, k, he, hs⟩ := h
  refine ⟨m, e, fun l => (k l : ℂ_[p]), fun l => truncatedWordSeries_ext fun w => he l w (by have := w.2; omega), fun v => ?_⟩
  obtain ⟨t, ht⟩ := hs v
  refine ⟨t, truncatedWordSeries_ext fun w => ?_⟩
  rw [wordCoeff_sum]
  exact ht w (by have := w.2; omega)

theorem derivationAddAd_gaugeTransform_conj_inv (hD : isAugmentedDerivation₂ D) (ℓ : truncatedWordSeries p R n) (u : (truncatedWordSeries p R n)ˣ) (y : truncatedWordSeries p R n) :
    derivationAddAd D (gaugeTransform D ℓ u) (↑u⁻¹ * y * ↑u) = ↑u⁻¹ * derivationAddAd D ℓ y * ↑u := by
  have h := derivationAddAd_conj hD ℓ u (↑u⁻¹ * y * ↑u)
  have hy : ↑u * (↑u⁻¹ * y * ↑u) * ↑u⁻¹ = y := by simp [mul_assoc]
  rw [hy] at h
  rw [h]; simp [mul_assoc]

theorem eq_sum_smul_conj_of_conj_inv_eq (u : (truncatedWordSeries p R n)ˣ) {m : ℕ} (e : Fin m → truncatedWordSeries p R n) (t : Fin m → ℂ_[p])
    (v : truncatedWordSeries p R n) (h : ↑u⁻¹ * v * ↑u = ∑ l, t l • e l) : v = ∑ l, t l • (↑u * e l * ↑u⁻¹) := by
  calc v = ↑u * (↑u⁻¹ * v * ↑u) * ↑u⁻¹ := by simp [mul_assoc]
    _ = _ := by rw [h, Finset.mul_sum, Finset.sum_mul]; simp only [mul_smul_comm, smul_mul_assoc]

theorem isIntegrallyDiagonalizableMod_derivationAddAd (hD : isAugmentedDerivation₂ D) {d : ℕ} {ℓ ξ : truncatedWordSeries p R n} (hSS : isIntegrallyDiagonalizableMod D (n + 1)) (hℓ : wordCoeff₂ ℓ emptyWord = 0)
    (hd1 : 1 ≤ d) (hξlow : ∀ w : W0 R n, w.1.length < d → wordCoeff₂ ξ w = 0)
    (hξne : ∃ w : W0 R n, w.1.length = d ∧ wordCoeff₂ ξ w ≠ 0) (hξeig : derivationAddAd D ℓ ξ = ξ) :
    isIntegrallyDiagonalizableMod (derivationAddAd D ℓ) (n + 1 - d) := by
  have hdg := isSpannedByEigenvectors_of_isIntegrallyDiagonalizableMod hSS
  obtain ⟨u, hu⟩ := exists_derivation_gaugeTransform_eq_zero hD hdg ℓ hℓ
  set l₀ := gaugeTransform D ℓ u with hl₀
  have hl1 : l₀ ∈ wordLengthFiltration p R n 1 := mem_wordLengthFiltration_one.mpr (gl_nil hD hℓ u)
  set ξ' : truncatedWordSeries p R n := ↑u⁻¹ * ξ * ↑u with hξ'
  have hback : ↑u * ξ' * ↑u⁻¹ = ξ := by simp [ξ', mul_assoc]
  have hT : derivationAddAd D ℓ ξ = ξ := hξeig
  have hT' : derivationAddAd D l₀ ξ' = ξ' := by rw [hl₀, hξ', derivationAddAd_gaugeTransform_conj_inv hD, hT]
  have hJ := jordan_eigenvector_add_nilpotent_of_commute hdg (commute_truncatedSeriesAd hD hu) (ad_nil hl1) (μ := 1) (f := ξ') (by
    rw [truncatedSeriesAd_apply, one_smul]
    conv_rhs => rw [← hT']
    simp only [derivationAddAd]; abel)
  have hcomm : l₀ * ξ' = ξ' * l₀ := sub_eq_zero.mp (by rw [← truncatedSeriesAd_apply]; exact hJ.1)
  have hDξ : D ξ' = ξ' := by rw [hJ.2, one_smul]
  have hξd : ξ ∈ wordLengthFiltration p R n d := fun w hw => hξlow w hw
  have hξ'd : ξ' ∈ wordLengthFiltration p R n d := J_rmul _ (J_lmul _ hξd)
  have hξ'0 : wordHomogeneousPart d ξ' ≠ 0 := by
    intro h0
    have h1 := conj_mem_wordLengthFiltration u (mem_wordLengthFiltration_succ hξ'd h0)
    rw [hback] at h1
    obtain ⟨w, hw, hne⟩ := hξne
    exact hne (h1 w (by omega))
  have hl0J := mem_wordLengthFiltration_of_commute hD hu hDξ hl1 hd1 hξ'd hξ'0 hcomm (n + 1 - d) le_rfl
  obtain ⟨m, e, k, he, hs⟩ := hSS
  refine ⟨m, fun l => ↑u * e l * ↑u⁻¹, k, fun l w hw => ?_, fun v => ?_⟩
  · have hDe : D (e l) = (k l : ℂ_[p]) • e l := truncatedWordSeries_ext fun w => he l w (by have := w.2; omega)
    have hTe : derivationAddAd D l₀ (e l) = (k l : ℂ_[p]) • e l + truncatedSeriesAd l₀ (e l) := by
      rw [derivationAddAd, truncatedSeriesAd_apply, hDe]; abel
    have hN : truncatedSeriesAd l₀ (e l) ∈ wordLengthFiltration p R n (n + 1 - d) :=
      Submodule.sub_mem _ (J_rmul _ hl0J) (J_lmul _ hl0J)
    beta_reduce
    rw [derivationAddAd_conj hD, ← hl₀, hTe, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, wordCoeff_add₂, wordCoeff_smul₂,
      (conj_mem_wordLengthFiltration u hN) w hw, add_zero]
  · obtain ⟨t, ht⟩ := hs (↑u⁻¹ * v * ↑u)
    have hv : (↑u⁻¹ * v * ↑u : truncatedWordSeries p R n) = ∑ l, t l • e l := truncatedWordSeries_ext fun w => by
      rw [wordCoeff_sum]; exact ht w (by have := w.2; omega)
    refine ⟨t, fun w _ => ?_⟩
    have h3 := congrArg (fun x => wordCoeff₂ x w) (eq_sum_smul_conj_of_conj_inv_eq u e t v hv)
    rw [wordCoeff_sum] at h3
    exact h3

theorem isIntegrallyDiagonalizableMod_sub_mulRight (hR : 2 ≤ R) (hD : isAugmentedDerivation₂ D) {ℓ : truncatedWordSeries p R n} (hSS : isIntegrallyDiagonalizableMod D (n + 1))
    (hℓ : wordCoeff₂ ℓ emptyWord = 0) (hSS2 : isIntegrallyDiagonalizableMod (derivationAddAd D ℓ) (n + 1)) : isIntegrallyDiagonalizableMod (fun y => D y - y * ℓ) n := by
  have hdg := isSpannedByEigenvectors_of_isIntegrallyDiagonalizableMod hSS
  obtain ⟨u, hu⟩ := exists_derivation_gaugeTransform_eq_zero hD hdg ℓ hℓ
  set l₀ := gaugeTransform D ℓ u with hl₀
  have hl1 : l₀ ∈ wordLengthFiltration p R n 1 := mem_wordLengthFiltration_one.mpr (gl_nil hD hℓ u)
  have hdg2 : isSpannedByEigenvectors (D + truncatedSeriesAd l₀) := by
    obtain ⟨m, f, k, hf, hs⟩ := hSS2
    refine ⟨m, fun l => ↑u⁻¹ * f l * ↑u, fun l => (k l : ℂ_[p]), fun l => ?_, fun v => ?_⟩
    · have hTf : derivationAddAd D ℓ (f l) = (k l : ℂ_[p]) • f l := truncatedWordSeries_ext fun w => hf l w (by have := w.2; omega)
      have h := derivationAddAd_gaugeTransform_conj_inv hD ℓ u (f l)
      rw [hTf, mul_smul_comm, smul_mul_assoc, ← hl₀] at h
      rw [LinearMap.add_apply, truncatedSeriesAd_apply, ← h, derivationAddAd]; abel
    · obtain ⟨t, ht⟩ := hs (↑u * v * ↑u⁻¹)
      have hv : (↑u * v * ↑u⁻¹ : truncatedWordSeries p R n) = ∑ l, t l • f l := truncatedWordSeries_ext fun w => by
        rw [wordCoeff_sum]; exact ht w (by have := w.2; omega)
      refine ⟨t, ?_⟩
      have := eq_sum_smul_conj_of_conj_inv_eq u⁻¹ f t v (by simpa using hv)
      simpa using this
  have hN := nilpotent_eq_zero_of_isSpannedByEigenvectors_add hdg (commute_truncatedSeriesAd hD hu) (ad_nil hl1) hdg2
  have hcent := mem_J_of_commute_generators hR (gl_nil hD hℓ u) (fun a => sub_eq_zero.mp (by rw [← truncatedSeriesAd_apply]; exact hN _))
  obtain ⟨m, e, k, he, hs⟩ := hSS
  refine ⟨m, fun l => e l * ↑u⁻¹, k, fun l w hw => ?_, fun v => ?_⟩
  · have hDe : D (e l) = (k l : ℂ_[p]) • e l := truncatedWordSeries_ext fun w => he l w (by have := w.2; omega)
    beta_reduce
    rw [derivation_sub_mulRight_conj hD ℓ u, hDe, sub_mul, smul_mul_assoc, wordCoeff_sub₂, wordCoeff_smul₂,
      (J_rmul _ (J_lmul (e l) hcent)) w hw, sub_zero]
  · obtain ⟨t, ht⟩ := hs (v * ↑u)
    have hv : (v * ↑u : truncatedWordSeries p R n) = ∑ l, t l • e l := truncatedWordSeries_ext fun w => by
      rw [wordCoeff_sum]; exact ht w (by have := w.2; omega)
    refine ⟨t, fun w _ => ?_⟩
    have hv2 : v = ∑ l, t l • (e l * ↑u⁻¹) := by
      calc v = v * ↑u * ↑u⁻¹ := by simp [mul_assoc]
        _ = _ := by rw [hv, Finset.sum_mul]; simp only [smul_mul_assoc]
    have h3 := congrArg (fun x => wordCoeff₂ x w) hv2
    rw [wordCoeff_sum] at h3
    exact h3

variable (p)

theorem eigenvector_property : DiagonalizableOfWeightOneEigenvector p := fun _ _ _ _ _ _ hDn hSS hℓ hd1 h1 h2 h3 =>
  isIntegrallyDiagonalizableMod_derivationAddAd (isAugmentedDerivation_wordMatrixToEnd hDn) hSS hℓ hd1 h1 h2 h3

theorem diagonalizableSubRightMul_holds : DiagonalizableSubRightMul p := fun _ _ _ _ hR hDn hSS hℓ h2 =>
  isIntegrallyDiagonalizableMod_sub_mulRight hR (isAugmentedDerivation_wordMatrixToEnd hDn) hSS hℓ h2

end
end AbsoluteGrothendieck.UniformWeights.TruncatedSeries
