import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TruncatedSeries.Gauge
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TruncatedSeries.CommutingWeights

namespace AbsoluteGrothendieck.UniformWeights.TruncatedSeries
open AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R n : ℕ}
variable {D : Module.End ℂ_[p] (truncatedWordSeries p R n)}

theorem isAugmentedDerivation_units_inv (hD : isAugmentedDerivation₂ D) (u : (truncatedWordSeries p R n)ˣ) : D ↑u⁻¹ = -(↑u⁻¹ * D ↑u * ↑u⁻¹) := by
  have h := hD.1 ↑u ↑u⁻¹
  rw [Units.mul_inv, isAugmentedDerivation_map_one hD] at h
  have h2 : ↑u⁻¹ * (D ↑u * ↑u⁻¹ + ↑u * D ↑u⁻¹) = 0 := by rw [← h, mul_zero]
  rw [mul_add, ← mul_assoc, Units.inv_mul_cancel_left] at h2
  exact eq_neg_of_add_eq_zero_right h2

def derivationAddAd (D : Module.End ℂ_[p] (truncatedWordSeries p R n)) (m y : truncatedWordSeries p R n) : truncatedWordSeries p R n := D y + m * y - y * m

theorem derivationAddAd_conj (hD : isAugmentedDerivation₂ D) (ℓ : truncatedWordSeries p R n) (u : (truncatedWordSeries p R n)ˣ) (y : truncatedWordSeries p R n) :
    derivationAddAd D ℓ (↑u * y * ↑u⁻¹) = ↑u * derivationAddAd D (gaugeTransform D ℓ u) y * ↑u⁻¹ := by
  simp only [derivationAddAd, gaugeTransform, hD.1, isAugmentedDerivation_units_inv hD]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, mul_assoc, Units.mul_inv_cancel_left,
    Units.mul_inv, mul_one]
  abel

theorem derivation_sub_mulRight_conj (hD : isAugmentedDerivation₂ D) (ℓ : truncatedWordSeries p R n) (u : (truncatedWordSeries p R n)ˣ) (y : truncatedWordSeries p R n) :
    D (y * ↑u⁻¹) - y * ↑u⁻¹ * ℓ = (D y - y * gaugeTransform D ℓ u) * ↑u⁻¹ := by
  simp only [gaugeTransform, hD.1, isAugmentedDerivation_units_inv hD]
  simp only [mul_add, add_mul, sub_mul, mul_neg, mul_assoc, Units.mul_inv, mul_one]
  abel

theorem conj_mem_wordLengthFiltration {k : ℕ} (u : (truncatedWordSeries p R n)ˣ) {y : truncatedWordSeries p R n} (hy : y ∈ wordLengthFiltration p R n k) :
    ↑u * y * ↑u⁻¹ ∈ wordLengthFiltration p R n k := J_rmul _ (J_lmul _ hy)

def truncatedSeriesAd (m : truncatedWordSeries p R n) : Module.End ℂ_[p] (truncatedWordSeries p R n) :=
  LinearMap.mulLeft ℂ_[p] m - LinearMap.mulRight ℂ_[p] m

theorem truncatedSeriesAd_apply (m y : truncatedWordSeries p R n) : truncatedSeriesAd m y = m * y - y * m := rfl

theorem commute_truncatedSeriesAd (hD : isAugmentedDerivation₂ D) {m : truncatedWordSeries p R n} (hm : D m = 0) : Commute D (truncatedSeriesAd m) := by
  apply LinearMap.ext
  intro y
  simp only [Module.End.mul_apply, truncatedSeriesAd_apply, map_sub, hD.1, hm, zero_mul, mul_zero, add_zero, zero_add]

theorem truncatedSeriesAd_pow_mem {m : truncatedWordSeries p R n} (hm : m ∈ wordLengthFiltration p R n 1) : ∀ j y, (truncatedSeriesAd m ^ j) y ∈ wordLengthFiltration p R n j := by
  intro j
  induction j with
  | zero => intro y; exact mem_wordLengthFiltration_zero _
  | succ j ih =>
    intro y
    rw [pow_succ', Module.End.mul_apply, truncatedSeriesAd_apply]
    have h1 := mul_mem_wordLengthFiltration hm (ih y)
    have h2 := mul_mem_wordLengthFiltration (ih y) hm
    rw [add_comm] at h1
    exact Submodule.sub_mem _ h1 h2

theorem ad_nil {m : truncatedWordSeries p R n} (hm : m ∈ wordLengthFiltration p R n 1) : truncatedSeriesAd m ^ (n + 1) = 0 :=
  LinearMap.ext fun y => eq_zero_of_mem_wordLengthFiltration_succ (truncatedSeriesAd_pow_mem hm _ y)

theorem mem_wordLengthFiltration_of_commute (hD : isAugmentedDerivation₂ D) {l ξ : truncatedWordSeries p R n} (hl : D l = 0) (hξ : D ξ = ξ) (hl1 : l ∈ wordLengthFiltration p R n 1)
    {d : ℕ} (hd1 : 1 ≤ d) (hξd : ξ ∈ wordLengthFiltration p R n d) (hξ0 : wordHomogeneousPart d ξ ≠ 0) (hc : l * ξ = ξ * l) :
    ∀ k, k ≤ n + 1 - d → l ∈ wordLengthFiltration p R n k := by
  intro k
  induction k with
  | zero => intro _; exact mem_wordLengthFiltration_zero _
  | succ k ih =>
    intro hk
    have hlk := ih (by omega)
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact hl1
    by_cases ha : wordHomogeneousPart k l = 0
    · exact mem_wordLengthFiltration_succ hlk ha
    exfalso
    have hz : wordHomogeneousPart k (0 : truncatedWordSeries p R n) = 0 := truncatedWordSeries_ext fun w => by rw [c_hc]; split_ifs <;> rfl
    have h := degree_mul_weight_eq_of_commute hD (k + d) k d rfl hk1 hd1 (by omega) (wordHomogeneousPart k l) (wordHomogeneousPart d ξ) 0 1 (H_hc k l)
      (H_hc d ξ) ha hξ0 (by rw [← hc_D hD hlk, hl, hz, zero_smul])
      (by rw [← hc_D hD hξd, hξ, one_smul])
      (by rw [← wordHomogeneousPart_mul hlk hξd, ← wordHomogeneousPart_mul hξd hlk, hc, add_comm])
    simp at h
    omega

theorem mem_J_of_commute_generators (hR : 2 ≤ R) {l : truncatedWordSeries p R n} (hl1 : wordCoeff₂ l emptyWord = 0)
    (hc : ∀ a : Fin R, l * letterSeries₂ a = letterSeries₂ a * l) : l ∈ wordLengthFiltration p R n n := by
  intro w hw
  obtain ⟨t, ht⟩ := w
  rcases t with _ | ⟨b, s⟩
  · exact hl1
  · let a : Fin R := if b.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hab : b ≠ a := by
      intro h; simp only [a] at h; split_ifs at h with h1 <;> rw [h] at h1 <;> simp at h1
    have hlen : (b :: s ++ [a]).length ≤ n := by simp at hw ⊢; omega
    have h1 := congrArg (fun x => wordCoeff₂ x ⟨b :: s ++ [a], hlen⟩) (hc a)
    rw [c_mulX_snoc, wordCoeff_letterSeries_mul_of_ne _ _ _ (by simpa using hab)] at h1
    exact h1

end
end AbsoluteGrothendieck.UniformWeights.TruncatedSeries
