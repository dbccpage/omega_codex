import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Points.ChainPoint
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem fv_injective₂ (a n M : ℕ) : Function.Injective (fv (O := O) D a n M) := by
  intro x y h
  have key : ∀ u v : Fin (n + 1), ∀ c : R0 O n, MvPowerSeries.X u * c = MvPowerSeries.X v → u = v := by
    intro u v c huv
    by_contra hne
    have := MvPowerSeries.X_dvd_iff.mp (huv ▸ dvd_mul_right _ c) (Finsupp.single v 1)
      (Finsupp.single_eq_of_ne hne)
    simp [MvPowerSeries.coeff_X] at this
  have hx := (constantCoeff_fv_chainPoint (O := O) (D := D) a n M x).2
  unfold fv at h hx
  split_ifs at h hx with h1 h2 h3
  · exact MvPowerSeries.X_inj.mp (mul_right_cancel₀ (right_ne_zero_of_mul hx) h)
  · exact key x y _ h
  · exact (key y x _ h.symm).symm
  · exact MvPowerSeries.X_inj.mp h

end ArtinAllFieldsProofs.GrowthAtP
