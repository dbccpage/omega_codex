import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.BoxBound.PlaneBoxes

namespace AbsoluteGrothendieck.SecondMomentDistributions.BoxBound
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def triangularFormMap {ι : Type} [Fintype ι] (γ : ℤ_[p]) (l l' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) :
    C(Lat p ι × Lat p ι, Lat p (Fin 2)) :=
  ⟨fun y => ![l y.1, γ * l y.1 + l' y.2], by
    have h1 : Continuous fun y : Lat p ι × Lat p ι => l y.1 :=
      (LinearMap.continuous_on_pi l).comp continuous_fst
    have h2 : Continuous fun y : Lat p ι × Lat p ι => l' y.2 :=
      (LinearMap.continuous_on_pi l').comp continuous_snd
    refine continuous_pi fun i => ?_
    fin_cases i
    · simpa using h1
    · exact (continuous_const.mul h1).add h2⟩

theorem triangularFormMap_apply_zero {ι : Type} [Fintype ι] (γ : ℤ_[p]) (l l' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p])
    (y : Lat p ι × Lat p ι) : triangularFormMap γ l l' y 0 = l y.1 := rfl

theorem triangularFormMap_apply_one {ι : Type} [Fintype ι] (γ : ℤ_[p]) (l l' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p])
    (y : Lat p ι × Lat p ι) : triangularFormMap γ l l' y 1 = γ * l y.1 + l' y.2 := rfl

end
end AbsoluteGrothendieck.SecondMomentDistributions.BoxBound
