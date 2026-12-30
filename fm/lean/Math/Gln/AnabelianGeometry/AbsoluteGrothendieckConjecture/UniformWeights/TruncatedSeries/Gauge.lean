import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TruncatedSeries.Derivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TruncatedSeries.Diagonalizable

namespace AbsoluteGrothendieck.UniformWeights.TruncatedSeries
open AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R n : ℕ}
variable {D : Module.End ℂ_[p] (truncatedWordSeries p R n)}

def gaugeTransform (D : Module.End ℂ_[p] (truncatedWordSeries p R n)) (ℓ : truncatedWordSeries p R n) (u : (truncatedWordSeries p R n)ˣ) : truncatedWordSeries p R n :=
  ↑u⁻¹ * ℓ * ↑u + ↑u⁻¹ * D ↑u

theorem gaugeTransform_one (hD : isAugmentedDerivation₂ D) (ℓ : truncatedWordSeries p R n) : gaugeTransform D ℓ 1 = ℓ := by
  simp [gaugeTransform, isAugmentedDerivation_map_one hD]

theorem gaugeTransform_mul (hD : isAugmentedDerivation₂ D) (ℓ : truncatedWordSeries p R n) (u v : (truncatedWordSeries p R n)ˣ) :
    gaugeTransform D ℓ (u * v) = ↑v⁻¹ * gaugeTransform D ℓ u * ↑v + ↑v⁻¹ * D ↑v := by
  rw [gaugeTransform, gaugeTransform, Units.val_mul, hD.1, mul_inv_rev, Units.val_mul]
  simp only [mul_add, add_mul, mul_assoc, Units.inv_mul_cancel_left]
  abel

theorem gl_nil (hD : isAugmentedDerivation₂ D) {ℓ : truncatedWordSeries p R n} (hℓ : wordCoeff₂ ℓ emptyWord = 0) (u : (truncatedWordSeries p R n)ˣ) :
    wordCoeff₂ (gaugeTransform D ℓ u) emptyWord = 0 := by
  simp only [gaugeTransform, wordCoeff_add₂, c_mul_nil, hℓ, hD.2, mul_zero, zero_mul, add_zero]

def oneAddUnit (y : truncatedWordSeries p R n) (hy : wordCoeff₂ y emptyWord = 0) : (truncatedWordSeries p R n)ˣ :=
  let h := exists_truncMul_inverse (K := ℂ_[p]) (1 + y : truncatedWordSeries p R n) (by
    show wordCoeff₂ (1 + y) emptyWord = 1
    rw [wordCoeff_add₂, hy, wordCoeff_one, if_pos rfl, add_zero])
  ⟨1 + y, h.choose, h.choose_spec.2.1, h.choose_spec.2.2⟩

theorem val_oneAddUnit (y : truncatedWordSeries p R n) (hy : wordCoeff₂ y emptyWord = 0) : ((oneAddUnit y hy : (truncatedWordSeries p R n)ˣ) : truncatedWordSeries p R n) = 1 + y :=
  rfl

theorem exists_derivation_gaugeTransform_eq_zero (hD : isAugmentedDerivation₂ D) (hd : isSpannedByEigenvectors D) (ℓ : truncatedWordSeries p R n) (hℓ : wordCoeff₂ ℓ emptyWord = 0) :
    ∃ u : (truncatedWordSeries p R n)ˣ, D (gaugeTransform D ℓ u) = 0 := by
  obtain ⟨P, Q, hP, hQ⟩ := exists_polynomial_projection_ker hd
  have hJ : ∀ k, ∀ q : ℂ_[p][X], ∀ x ∈ wordLengthFiltration p R n k, aeval D q x ∈ wordLengthFiltration p R n k :=
    fun k q => aeval_apply_mem_of_invariant₂ D (wordLengthFiltration p R n k) (fun x hx => derivation_mem_wordLengthFiltration hD hx) q
  have hPP : ∀ x, aeval D P (x - aeval D P x) = 0 := by
    intro x; rw [hQ, ← apply_aeval_comm D P, hP]
  have hPP' : ∀ x, aeval D P (aeval D P x) = aeval D P x := by
    intro x; have := hPP x; rw [map_sub, sub_eq_zero] at this; exact this.symm
  have key : ∀ k, 1 ≤ k → ∃ u : (truncatedWordSeries p R n)ˣ,
      gaugeTransform D ℓ u - aeval D P (gaugeTransform D ℓ u) ∈ wordLengthFiltration p R n k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · refine ⟨1, ?_⟩
        rw [gaugeTransform_one hD]
        have h1 : ℓ ∈ wordLengthFiltration p R n 1 := mem_wordLengthFiltration_one.mpr hℓ
        exact Submodule.sub_mem _ h1 (hJ 1 P ℓ h1)
      obtain ⟨u, hu⟩ := ih hk1
      set l := gaugeTransform D ℓ u with hl
      set y := l - aeval D P l with hy
      have hl1 : l ∈ wordLengthFiltration p R n 1 := mem_wordLengthFiltration_one.mpr (gl_nil hD hℓ u)
      set y' := -aeval D Q y with hy'
      have hy'J : y' ∈ wordLengthFiltration p R n k := Submodule.neg_mem _ (hJ k Q y hu)
      have hy'0 : wordCoeff₂ y' emptyWord = 0 := mem_wordLengthFiltration_one.mp (wordLengthFiltration_antitone hk1 hy'J)
      let v := oneAddUnit y' hy'0
      have hDv : D ↑v = -y := by
        rw [val_oneAddUnit, map_add, isAugmentedDerivation_map_one hD, zero_add, hy', map_neg, ← hQ, hPP, sub_zero]
      set w : truncatedWordSeries p R n := ↑v⁻¹ with hw
      have hw1 : w - 1 ∈ wordLengthFiltration p R n k := by
        have h1 : w * (1 + y') = 1 := by rw [hw, ← val_oneAddUnit y' hy'0]; exact Units.inv_mul v
        have h2 : w - 1 = -(w * y') := by
          rw [mul_add, mul_one] at h1; rw [← h1]; abel
        rw [h2]; exact Submodule.neg_mem _ (J_lmul w hy'J)
      have he : gaugeTransform D ℓ (u * v) - (l - y) ∈ wordLengthFiltration p R n (k + 1) := by
        rw [gaugeTransform_mul hD, hDv, ← hl, ← hw]
        have h3 : w * l * ↑v + w * -y - (l - y) = (w - 1) * l * ↑v + l * y' + (w - 1) * -y := by
          rw [val_oneAddUnit]; noncomm_ring
        rw [h3]
        refine Submodule.add_mem _ (Submodule.add_mem _ (J_rmul _ (mul_mem_wordLengthFiltration hw1 hl1))
          (by simpa [add_comm] using mul_mem_wordLengthFiltration hl1 hy'J))
          (wordLengthFiltration_antitone (show k + 1 ≤ k + k by omega) (mul_mem_wordLengthFiltration hw1 (Submodule.neg_mem _ hu)))
      refine ⟨u * v, ?_⟩
      set g := gaugeTransform D ℓ (u * v)
      set e := g - (l - y)
      have hg : g = aeval D P l + e := by
        simp only [e, hy]; abel
      have h4 : g - aeval D P g = e - aeval D P e := by
        rw [hg, map_add, hPP']; abel
      rw [h4]
      exact Submodule.sub_mem _ he (hJ _ P e he)
  obtain ⟨u, hu⟩ := key (n + 1) (by omega)
  refine ⟨u, ?_⟩
  have h0 := sub_eq_zero.mp (eq_zero_of_mem_wordLengthFiltration_succ hu)
  rw [h0, hP]

end
end AbsoluteGrothendieck.UniformWeights.TruncatedSeries
