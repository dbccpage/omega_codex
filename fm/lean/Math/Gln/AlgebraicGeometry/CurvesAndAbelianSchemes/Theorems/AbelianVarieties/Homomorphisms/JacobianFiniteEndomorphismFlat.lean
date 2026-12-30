import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkRegular
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianIntegralOverField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Dimension.KrullStalkDimensionFiniteEndomorphism
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasiFinite.KrullFiniteFibreStalkDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Flatness.KrullMiracleFlatness
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_flat_of_isFinite
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace IsogenyFlat

variable {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}

private theorem _root_.IsogenyFlat.isLocallyNoetherian (hA : AbelianSchemePropertyBundle K f) : IsLocallyNoetherian A := by
  haveI : Smooth f := hA.smooth
  exact LocallyOfFiniteType.isLocallyNoetherian f

p2m_export "IsogenyFlat" "isLocallyNoetherian"

theorem flat_stalkMap (hA : AbelianSchemePropertyBundle K f) (β : SchemeHomOver f f)
    [IsFinite β.1] (x : A) : (β.1.stalkMap x).hom.Flat := by
  haveI : Smooth f := hA.smooth
  haveI : IsIntegral A := AbelianSchemePropertyBundle.isIntegral_of_field hA
  haveI : IsLocallyNoetherian A := isLocallyNoetherian hA

  haveI hx : IsRegularLocalRing (A.presheaf.stalk x) := Smooth.isRegularLocalRing_stalk (f := f) x
  haveI hy : IsRegularLocalRing (A.presheaf.stalk (β.1.base x)) :=
    Smooth.isRegularLocalRing_stalk (f := f) (β.1.base x)

  letI alg : Algebra (A.presheaf.stalk (β.1.base x)) (A.presheaf.stalk x) :=
    (β.1.stalkMap x).hom.toAlgebra
  haveI : IsLocalHom (algebraMap (A.presheaf.stalk (β.1.base x)) (A.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (β.1.stalkMap x).hom)

  have exists_place_above₆ : ringKrullDim ((A.presheaf.stalk x) ⧸
      (IsLocalRing.maximalIdeal (A.presheaf.stalk (β.1.base x))).map
        (algebraMap (A.presheaf.stalk (β.1.base x)) (A.presheaf.stalk x))) = 0 :=
    AlgebraicGeometry.IsFinite.ringKrullDim_stalk_quotient_eq_zero β.1 x

  have hdim : ringKrullDim (A.presheaf.stalk x) =
      ringKrullDim (A.presheaf.stalk (β.1.base x)) :=
    AlgebraicGeometry.ringKrullDim_stalk_eq_of_isFinite_endomorphism (f := f) β.1 β.2 x

  have hflat : Module.Flat (A.presheaf.stalk (β.1.base x)) (A.presheaf.stalk x) :=
    Module.Flat.of_isLocalHom_of_isRegularLocalRing_of_ringKrullDim_quotient_eq_zero
      (A.presheaf.stalk (β.1.base x)) (A.presheaf.stalk x) exists_place_above₆ hdim
  exact hflat

theorem main (hA : AbelianSchemePropertyBundle K f) (β : SchemeHomOver f f) [IsFinite β.1] :
    Flat β.1 :=
  Flat.of_stalkMap β.1 (flat_stalkMap hA β)

end IsogenyFlat

theorem solution
    (K : Type u) [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
    (hA : AbelianSchemePropertyBundle K f) (β : SchemeHomOver f f) [IsFinite β.1] :
    Flat β.1 :=
  IsogenyFlat.main hA β

end
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_flat_of_isFinite
end FermatProofs
end
section
attribute [-instance] instTopologicallyFGOfFiniteType
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.flat_of_isFinite
    (K : Type u) [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
    (hA : AbelianSchemePropertyBundle K f) (β : SchemeHomOver f f) [IsFinite β.1] :
    Flat β.1 := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_flat_of_isFinite.solution
end
