module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.IntegralClosure

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Ring

theorem integral_closure_normal_of_finite_holds : IntegralClosureNormalOfFinite := by
  intro k S K L _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  exact ⟨IsNoetherianRing.of_finite S _, integralClosure.isIntegrallyClosedOfFiniteExtension K,
    integralClosure.isFractionRing_of_finite_extension K L⟩

end AbcNumberFields.ThetaHeights.Ring
