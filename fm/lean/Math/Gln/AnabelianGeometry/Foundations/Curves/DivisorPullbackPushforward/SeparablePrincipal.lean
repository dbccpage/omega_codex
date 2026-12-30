import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.PrincipalStatement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.FiniteDegree
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.DivisorOfNorm

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem separablePushforwardPrincipal_holds : SeparablePushforwardPrincipal := by
  intro k F E _ _ _ _ _ hk hF hE a hsep D' D hD' hPh
  haveI := hk
  letI : Algebra F E := a.toRingHom.toAlgebra
  haveI : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq (fun c => (a.commutes c).symm)
  haveI : FiniteDimensional F E := finiteDimensional_of_funField_algHom hF hE a
  haveI : Algebra.IsSeparable F E := hsep
  let Ω := SeparableClosure E
  haveI : IsScalarTower F E Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsSeparable F Ω := Algebra.IsSeparable.trans F E Ω
  haveI : IsSepClosure F Ω := ⟨inferInstance, inferInstance⟩
  haveI : IsGalois F Ω := inferInstance
  let L := IntermediateField.normalClosure F E Ω
  haveI : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite F E L
  letI : Algebra k L := ((algebraMap F L).comp (algebraMap k F)).toAlgebra
  haveI : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower k E L := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [IsScalarTower.algebraMap_apply k F E c, ← IsScalarTower.algebraMap_apply F E L]
    rfl)
  have ha : IsScalarTower.toAlgHom k F E = a := AlgHom.ext fun _ => rfl
  rw [← ha] at hPh
  exact pushforward_principal_of_galois (L := L) hF hE D' D hD' hPh

end PadicSections.G.Mv
