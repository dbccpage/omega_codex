import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.NormOrder
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.H

theorem isDivOf_norm {K F' F : Type} [Field K] [IsAlgClosed K] [Field F'] [Field F]
    [Algebra K F'] [Algebra K F] [Algebra F' F] [IsScalarTower K F' F] [FiniteDimensional F' F]
    [Algebra.IsSeparable F' F] (hF' : IsFunField K F') (hF : IsFunField K F) (f : F) (hf0 : f ≠ 0)
    (D : HDiv K F) (hfD : IsDivOf K F f D) :
    IsDivOf K F' (Algebra.norm F' f) (DivisorRestrictionPushforward (F' := F') D) := by
  intro P t ht
  letI : Algebra P.1 F := ((algebraMap F' F).comp (algebraMap P.1 F')).toAlgebra
  haveI : IsScalarTower P.1 F' F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := place_isDiscreteValuationRing₂ hF' P
  exact valuation_norm_eq_pow_divisor_norm P hF ht f hf0 D hfD

end G
end PadicSections
