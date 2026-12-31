import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs
import Gln.AnabelianGeometry.Foundations.FunctionFields.FinitenessOfPoints.PrimeNineteenGeometric

noncomputable section

namespace PadicSections
namespace K

open H

structure OcticCurveData where
  F : Type
  [fld : Field F]
  [alg : Algebra TOm F]
  C : KCurve TOm F H.tf
  lift : (TOm ≃ₐ[ℚ] TOm) → B.ConstantPreservingAut₃ TOm F
  hlift : ∀ σ, C.Lifts σ.toRingEquiv (lift σ).σ
  act : (TOm ≃ₐ[ℚ] TOm) →* AddMonoid.End (B.Pic TOm F)
  hact : ∀ σ z, act σ z = B.Pic.push (lift σ) z

attribute [instance] OcticCurveData.fld OcticCurveData.alg

def OcticCurveData.D (T : OcticCurveData) : JacobianGaloisData (B.Pic TOm T.F) := ⟨T.C.kap, T.act⟩

def OcticCurveDataNonempty : Prop := Nonempty OcticCurveData

def OcticClassMapEquivariant : Prop := ∀ T : OcticCurveData, TEquiv T.D

def OcticTorsionFixed : Prop := ∀ T : OcticCurveData, TorsionFixedOverNumberField T.D

def OcticTorsionScalars : Prop := ∀ T : OcticCurveData, HasGaloisScalarOnPrimaryTorsion T.D

def OcticAbelMultiples : Prop := ∀ T : OcticCurveData, AbelFunctionOfMultipleClass T.D

def OcticFundamentalGroupData : Prop := ∀ T : OcticCurveData, TPiGeo 19 T.D

def OcticReductionAtNineteen : Prop := ∀ T : OcticCurveData, ResidueTorsionUniformBound T.D

def OcticLimitsAlgebraicTorsion : Prop := ∀ T : OcticCurveData, LimitPointIsAlgebraicTorsion T.D

theorem existsJacobianDataLimitReduction_of (hX : OcticCurveDataNonempty) (hE : OcticClassMapEquivariant) (hF : OcticTorsionFixed) (hS : OcticTorsionScalars) (hA : OcticAbelMultiples)
    (hL : OcticLimitsAlgebraicTorsion) (hR : OcticReductionAtNineteen) : ExistsJacobianDataLimitReduction := by
  obtain ⟨T⟩ := hX
  exact ⟨B.Pic TOm T.F, inferInstance, T.D, hE T, hF T, hS T, hA T, hL T, hR T⟩

theorem tJacGeo_of (hX : OcticCurveDataNonempty) (hE : OcticClassMapEquivariant) (hF : OcticTorsionFixed) (hS : OcticTorsionScalars) (hA : OcticAbelMultiples)
    (hP : OcticFundamentalGroupData) (hR : OcticReductionAtNineteen) : TJacGeo := by
  obtain ⟨T⟩ := hX
  exact ⟨B.Pic TOm T.F, inferInstance, T.D, hE T, hF T, hS T, hA T, hP T, hR T⟩

end K
end PadicSections

end
