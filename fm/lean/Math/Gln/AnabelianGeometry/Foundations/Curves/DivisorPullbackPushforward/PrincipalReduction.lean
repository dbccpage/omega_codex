import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.PrincipalStatement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.Pushforward
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.FiniteDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GaussRing.FiniteExtensionFunctionField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem divisorPushforwardPrincipal_of_separable_inseparable (hSep : SeparablePushforwardPrincipal) (hRad : PurelyInseparablePushforwardPrincipal) : DivisorPushforwardPrincipal := by
  intro k F E _ _ _ _ _ hk hF hE a D' D hD' hPh
  haveI := hk
  letI : Algebra F E := a.toRingHom.toAlgebra
  haveI : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq (fun c => (a.commutes c).symm)
  haveI : FiniteDimensional F E := finiteDimensional_of_funField_algHom hF hE a
  let S := separableClosure F E
  have hS : B.IsFunField k S := PadicSections.V.isFunField_of_finiteDimensional₇ hF
  haveI : IsScalarTower k S E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let a1 : F →ₐ[k] S := IsScalarTower.toAlgHom k F S
  let a2 : S →ₐ[k] E := IsScalarTower.toAlgHom k S E
  have hsep : @Algebra.IsSeparable F S _ _ a1.toRingHom.toAlgebra := by
    have h : Algebra.IsSeparable F S := inferInstance
    convert h
    exact Algebra.algebra_ext _ _ (fun _ => rfl)
  have hpi : @IsPurelyInseparable S E _ _ a2.toRingHom.toAlgebra := by
    have h : IsPurelyInseparable S E := inferInstance
    convert h
    exact Algebra.algebra_ext _ _ (fun _ => rfl)
  obtain ⟨D1, hD1⟩ := (divisorPushforwardAdditive_holds k S E hk hS hE a2).1 D'
  have P1 := hRad k S E hk hS hE a2 hpi D' D1 hD' hD1
  obtain ⟨D2, hD2⟩ := (divisorPushforwardAdditive_holds k F S hk hF hS a1).1 D1
  have P2 := hSep k F S hk hF hS a1 hsep D1 D2 P1 hD2
  have hc := divisorPushforwardComp_holds k F S E hk hF hS hE a1 a2 D' D1 D2 hD1 hD2
  have hcomp : a2.comp a1 = a := AlgHom.ext fun _ => rfl
  rw [hcomp] at hc
  rw [(divisorPushforwardAdditive_holds k F E hk hF hE a).2.1 D' D D2 hPh hc]
  exact P2

end PadicSections.G.Mv
