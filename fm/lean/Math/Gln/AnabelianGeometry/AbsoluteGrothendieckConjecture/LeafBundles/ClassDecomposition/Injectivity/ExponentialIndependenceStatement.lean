import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

def expIndependentOverTate (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp] [CompleteSpace Cp]
    [CharZero Cp] (p : ℕ) : Prop :=
  p.Prime → ‖(p : Cp)‖ = (p : ℝ)⁻¹ → ∀ ρ : ℝ, 0 < ρ → ∀ (m : ℕ) (lam : Fin m → Cp)
    (hh : Fin m → PowerSeries Cp),
    (∀ i j, i ≠ j → expConvergenceRadius p < ρ * ‖lam i - lam j‖) →
    (∀ i, Filter.Tendsto (fun k : ℕ => ‖PowerSeries.coeff k (hh i)‖ * ρ ^ k) Filter.atTop (nhds 0)) →
    ∑ i, PowerSeries.rescale (lam i) (PowerSeries.exp Cp) * hh i = 0 → ∀ i, hh i = 0

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
