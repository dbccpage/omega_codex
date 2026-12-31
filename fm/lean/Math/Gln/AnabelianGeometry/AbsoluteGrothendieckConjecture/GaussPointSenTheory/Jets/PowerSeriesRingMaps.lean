import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.Defs

namespace AbsoluteGrothendieck.GaussPointSenTheory.J

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.J

noncomputable section

variable {p : ℕ} [Fact p.Prime] {h g : ℕ} {K : Type*} [NontriviallyNormedField K]
  [IsUltrametricDist K]

structure powerSeriesRingMapHyp (r : ℝ) (io : ℂ_[p] →+* K) (z : Fin h → ℂ_[p])
    (φ : MvPowerSeries (Fin h) ℂ_[p] → MvPowerSeries (Fin g) K) : Prop where
  r_pos : 0 < r
  r_lt : r < 1
  io_norm : ∀ a, ‖io a‖ = ‖a‖
  add : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] h r, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] h r, φ (f + f') = φ f + φ f'
  mul : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] h r, ∀ f' ∈ tateAlgebraEqualRadius ℂ_[p] h r, φ (f * f') = φ f * φ f'
  map_C : ∀ c : ℂ_[p], φ (C c) = C (io c)
  const_le : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] h r,
    ‖constantCoeff (φ f)‖ ≤ polyradiusGaussNorm (fun _ : Fin h => r) f
  z_eq : ∀ i, constantCoeff (φ (X i)) = io (z i)
  z_le : ∀ i, ‖z i‖ ≤ r

end

end AbsoluteGrothendieck.GaussPointSenTheory.J
