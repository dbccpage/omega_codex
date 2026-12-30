import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.GrowthVectors.PolynomialBounds

namespace AbsoluteGrothendieck.DiscClassDeformation.GrowthVectors
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h R f : ℕ} (L : LeafModule₂ p CC m h R f) {r : Fin (m + 1) → ℝ}

theorem euler_inv_s_pow (w : Fin (m + 1) → ℤ) (hw : w 0 = 1) (B : ℕ) :
    EulerDerivationFractionField w ((sK m CC)⁻¹ ^ B) = -(B : LeafSeriesFractionField m CC) * (sK m CC)⁻¹ ^ B := by
  have h1 : sK m CC ^ B * (sK m CC)⁻¹ ^ B = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ sK_ne, one_pow]
  have h2 := fractionEuler_mul w (sK m CC ^ B) ((sK m CC)⁻¹ ^ B)
  rw [h1, fractionEuler_one] at h2
  have h3 := fractionEuler_sK_pow (CC := CC) (m := m) w hw B
  linear_combination (-(sK m CC)⁻¹ ^ B) * h2 - ((sK m CC)⁻¹ ^ B) ^ 2 * h3 -
    (EulerDerivationFractionField w ((sK m CC)⁻¹ ^ B) + (B : LeafSeriesFractionField m CC) * (sK m CC)⁻¹ ^ B) * h1

def shiftedOperatorCoefficient (a : Fin (m + 1) → Fin h → ℤ_[p]) (B : ℕ) (g : PS m CC) : PS m CC :=
  (∑ i : Fin m, MvPowerSeries.C ((L.w i.succ : CC) * L.β i.succ (a i.succ)) * MvPowerSeries.X i.succ) * g +
    WeightedEulerOperator L.w g - MvPowerSeries.C (B : CC) * g

theorem euler_bracket_mul (hw : L.w 0 = 1) (a : Fin (m + 1) → Fin h → ℤ_[p]) (g : PS m CC) :
    (ik (WeightedEulerOperator L.w (AbsoluteGrothendieck.DiscClassDeformation.br L.β a * g)) : LeafSeriesFractionField m CC) =
      (ik (MvPowerSeries.C (L.β 0 (a 0))) * sK m CC +
        ik (∑ i : Fin m, MvPowerSeries.C ((L.w i.succ : CC) * L.β i.succ (a i.succ)) * MvPowerSeries.X i.succ)) *
        ik (AbsoluteGrothendieck.DiscClassDeformation.br L.β a * g) + ik (AbsoluteGrothendieck.DiscClassDeformation.br L.β a) * ik (WeightedEulerOperator L.w g) := by
  rw [seriesEuler_mul, seriesEuler_exp_eq_mul, Fin.sum_univ_succ, hw]
  simp only [Int.cast_one, one_mul, map_add, map_mul, fractionCoord_eq_X_zero]
  ring

theorem th_scalar (hw : L.w 0 = 1) (a : Fin (m + 1) → Fin h → ℤ_[p]) (B : ℕ) (g : PS m CC) :
    (sK m CC)⁻¹ * EulerDerivationFractionField L.w ((sK m CC)⁻¹ ^ B * ik (AbsoluteGrothendieck.DiscClassDeformation.br L.β a * g)) -
      ik (MvPowerSeries.C (L.β 0 (a 0))) * ((sK m CC)⁻¹ ^ B * ik (AbsoluteGrothendieck.DiscClassDeformation.br L.β a * g)) =
      (sK m CC)⁻¹ ^ (B + 1) * ik (AbsoluteGrothendieck.DiscClassDeformation.br L.β a * shiftedOperatorCoefficient L a B g) := by
  have hus : (sK m CC)⁻¹ * sK m CC = 1 := inv_mul_cancel₀ sK_ne
  rw [fractionEuler_mul, euler_inv_s_pow L.w hw, fractionEuler_toFraction, euler_bracket_mul L hw, shiftedOperatorCoefficient]
  simp only [map_add, map_sub, map_mul, map_natCast]
  linear_combination (ik (MvPowerSeries.C (L.β 0 (a 0))) * (sK m CC)⁻¹ ^ B *
    (ik (AbsoluteGrothendieck.DiscClassDeformation.br L.β a) * ik g)) * hus

theorem th_step (hw : L.w 0 = 1) (a : Fin (m + 1) → Fin h → ℤ_[p]) (B : ℕ) (g : PS m CC) (γ : CC)
    (ψ : Fin R → LeafSeriesFractionField m CC) :
    L.pol (Polynomial.X - Polynomial.C (γ + L.β 0 (a 0))) (((sK m CC)⁻¹ ^ B * ik (AbsoluteGrothendieck.DiscClassDeformation.br L.β a * g)) • ψ) =
      ((sK m CC)⁻¹ ^ B * ik (AbsoluteGrothendieck.DiscClassDeformation.br L.β a * g)) • L.pol (Polynomial.X - Polynomial.C γ) ψ +
      ((sK m CC)⁻¹ ^ (B + 1) * ik (AbsoluteGrothendieck.DiscClassDeformation.br L.β a * shiftedOperatorCoefficient L a B g)) • ψ := by
  rw [pol_X_sub_C, pol_X_sub_C, nabla_smul_leibniz, ← th_scalar L hw a B g]
  funext j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_add]
  ring

theorem normLe_shiftedOperatorCoefficient (hr : ∀ i, 0 ≤ r i) {μ : ℝ} (h1 : 1 ≤ μ * r 0)
    (hC : ∀ (i : Fin m) a, ‖(L.w i.succ : CC) * L.β i.succ a‖ * r i.succ ≤ μ * r 0)
    (a : Fin (m + 1) → Fin h → ℤ_[p]) (B : ℕ) {g : PS m CC} {K' : ℝ} (hg : HasGaussNormLe r g K') :
    HasGaussNormLe r (shiftedOperatorCoefficient L a B g) (μ * r 0 * K') := by
  have hK' : 0 ≤ K' := Le_nonneg hr hg
  have hμr : 0 ≤ μ * r 0 := zero_le_one.trans h1
  have hS : HasGaussNormLe r (∑ i : Fin m, MvPowerSeries.C ((L.w i.succ : CC) * L.β i.succ (a i.succ)) *
      MvPowerSeries.X i.succ : PS m CC) (μ * r 0) :=
    gaussLe_sum hr _ _ hμr fun i _ =>
      gaussLe_mono (gaussLe_mul hr (gaussLe_C _) (gaussLe_X hr _)) (hC i (a i.succ))
  have hE : HasGaussNormLe r (WeightedEulerOperator L.w g) (μ * r 0 * K') :=
    gaussLe_mono (le_seriesEuler_of_le L.w hr hg) (le_mul_of_one_le_left hK' h1)
  have hB : HasGaussNormLe r (MvPowerSeries.C (B : CC) * g) (μ * r 0 * K') :=
    gaussLe_mono (gaussLe_mul hr (gaussLe_C _) hg)
      ((mul_le_of_le_one_left hK' (th_norm_nat_le B)).trans (le_mul_of_one_le_left hK' h1))
  have := gaussLe_sub hr (gaussLe_add hr (gaussLe_mul hr hS hg) hE) hB
  rw [shiftedOperatorCoefficient]
  simpa only [max_self] using this

theorem localizedNormLe_inv_s_pow_mul_bracket_mul (hr0 : 0 < r 0) (a : Fin (m + 1) → Fin h → ℤ_[p]) {g : PS m CC} {K' : ℝ} (hg : HasGaussNormLe r g K') :
    ∀ B : ℕ, NLe L.β r ((sK m CC)⁻¹ ^ B * ik (AbsoluteGrothendieck.DiscClassDeformation.br L.β a * g)) (K' / r 0 ^ B) := by
  intro B
  induction B with
  | zero => simpa using NLe_of_HLe (HLe_ex (β := L.β) a hg)
  | succ B ih =>
    have := NLe_sK_inv_mul hr0 ih
    rwa [← mul_assoc, ← pow_succ', div_div, ← pow_succ] at this

end
end AbsoluteGrothendieck.DiscClassDeformation.GrowthVectors
