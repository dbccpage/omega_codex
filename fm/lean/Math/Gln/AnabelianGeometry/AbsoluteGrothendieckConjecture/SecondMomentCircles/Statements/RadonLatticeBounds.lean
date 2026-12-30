import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def RadonProductBound : Prop :=
  ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (ν : Dist p (Lat p ι × Lat p ι')) (R₀ R : ℝ),
    Rat p ν → BddInd p ν R₀ →
    (∀ (l : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (l' : Lat p ι' →ₗ[ℤ_[p]] ℤ_[p])
      (f : LocallyConstant (Lat p ι × Lat p ι') ℂ_[p])
      (g : LocallyConstant (ℤ_[p] × ℤ_[p]) ℂ_[p]) (S : Set (ℤ_[p] × ℤ_[p])),
      IsInd p g S → (∀ y, f y = g (l y.1, l' y.2)) → ‖ν f‖ ≤ R) →
    BddInd p ν R

end
end AbsoluteGrothendieck.SecondMomentDistributions
