import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Cusps.PadicPowers
namespace AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCusps
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries
  AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂ AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime] {R : ℕ}
variable {V : Type} [Group V] [TopologicalSpace V] {b : Fin R → (⊤ : Subgroup V)}
  {μ : V → List (Fin R) → ℤ_[p]}

theorem lg_mu0_eq_linear_combination_pow (hμ : IsMagnusSeries₂ p b μ) (z : V) :
    lg p (mu0 p μ 4 z - truncOne) = (1 / 12 : ℂ_[p]) • ((-25 : ℂ_[p]) • mu0 p μ 4 (z ^ 0)
      + (48 : ℂ_[p]) • mu0 p μ 4 (z ^ 1) + (-36 : ℂ_[p]) • mu0 p μ 4 (z ^ 2)
      + (16 : ℂ_[p]) • mu0 p μ 4 (z ^ 3) + (-3 : ℂ_[p]) • mu0 p μ 4 (z ^ 4)) := by
  have h := truncatedBinomialPower_finite_difference_eq_log p (mu0 p μ 4 z - truncOne) 1
  rw [one_smul, mul_one, mul_one, mul_one] at h
  rw [← h]
  simp only [magnus_pow_eq_truncatedBinomialPower p hμ]
  push_cast
  rfl

theorem padicInertia_smul_lg_mu0 (hμ : IsMagnusSeries₂ p b μ) (z : V) (σ : padicInertiaSubgroup p) (j : W0 R 4) :
    σ • lg p (mu0 p μ 4 z - truncOne) j = lg p (mu0 p μ 4 z - truncOne) j := by
  rw [lg_mu0_eq_linear_combination_pow p hμ]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mu0]
  set φ := MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ with hφ
  have hio : ∀ y : ℤ_[p], φ (padicIntToComplexPadic p y) = padicIntToComplexPadic p y := fun y => inertia_smul_padicIntToComplexPadic p σ y
  show φ _ = _
  simp only [map_mul, map_add, map_neg, map_div₀, map_one, map_ofNat, hio]

theorem infiniteMatrixMulVec_log_eq_self {H : Subgroup (padicInertiaSubgroup p)} (ρ : H →* MulAut V) (hμ : IsMagnusSeries₂ p b μ) (f : H → V) (z : V)
    (hz : TwistActsByCharacterPower p ρ f z) (Θ : W0 R 4 → W0 R 4 → ℂ_[p]) (hΘ : Der p ρ μ 4 f f Θ) :
    infiniteMatrixMulVec p Θ (lg p (mu0 p μ 4 z - truncOne)) = lg p (mu0 p μ 4 z - truncOne) := by
  obtain ⟨e, he, he1, H2, hH2o, _, hAt⟩ := hz
  obtain ⟨H1, B, hH1o, hyp172, hact, _, hD⟩ := hΘ
  have h := log_eig p H1 (H1 ⊓ H2) B Θ hD (hH1o.inter hH2o) inf_le_left
    (lg p (mu0 p μ 4 z - truncOne)) (padicInertia_smul_lg_mu0 p hμ z) 1 ?_
  · simpa using h
  · intro σ hσ
    have hσH : σ ∈ H := hyp172 hσ.1
    have hz := hAt ⟨σ, hσH⟩ hσ.2
    have hn : ∀ n : ℕ, infiniteMatrixMulVec p (repMatrixComplexPadic p B σ) (mu0 p μ 4 (z ^ n)) =
        truncatedBinomialPower p (mu0 p μ 4 z - truncOne) ((n : ℂ_[p]) * padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ)) := by
      intro n
      rw [log_app_mu p ρ f f B ⟨σ, hσH⟩ (hact ⟨σ, hσH⟩ hσ.1), map_pow, ← conj_pow, hz, ← map_pow,
        ← ofAdd_nsmul, magnus_padicPow_eq_truncatedBinomialPower p hμ e he, he1, nsmul_eq_mul,
        show padicIntToComplexPadic p ((n : ℤ_[p]) * inertiaCyclotomicCharVal p σ) = padicIntToComplexPadic p (n : ℤ_[p]) * padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ)
          from map_mul _ _ _,
        show padicIntToComplexPadic p (n : ℤ_[p]) = (n : ℂ_[p]) from map_natCast _ n]
    rw [pow_one, ← truncatedBinomialPower_finite_difference_eq_log p (mu0 p μ 4 z - truncOne) (padicIntToComplexPadic p (inertiaCyclotomicCharVal p σ)), lg_mu0_eq_linear_combination_pow p hμ]
    simp only [app_smul, app_add, hn]
    push_cast
    rw [zero_mul, one_mul]

end
end AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCusps
