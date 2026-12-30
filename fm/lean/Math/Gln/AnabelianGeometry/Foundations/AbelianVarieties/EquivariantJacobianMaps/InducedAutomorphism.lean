import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.CurveMapReduction
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.PushforwardDimension

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section N

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem divisor_push_mem_degreeZero {C : Cv k Ω} (s : B.ConstantPreservingAut₃ Ω C.F) (D : C.Dv) (hD : D ∈ B.DegreeZeroDivisors Ω C.F) :
    B.HDiv.push s D ∈ B.DegreeZeroDivisors Ω C.F := by
  have h1 : B.HDiv.deg D = 0 := hD
  change (B.HDiv.push s D).deg = 0
  rw [DivisorPushAutomorphism.deg_push s D]; exact h1

def DegreeZeroDivisorPushHom {C : Cv k Ω} {T : ThetaVarietyData k Ω} (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (s : B.ConstantPreservingAut₃ Ω C.F) : T.M →+ T.M where
  toFun X := i.symm ⟨B.HDiv.push s (i X : C.Dv), divisor_push_mem_degreeZero s _ (i X).2⟩
  map_zero' := by
    rw [← i.symm.map_zero]; congr 1; apply Subtype.ext; simp
  map_add' X Y := by
    rw [← i.symm.map_add]; congr 1; apply Subtype.ext; simp

theorem degreeZeroDivisorPushHom_spec {C : Cv k Ω} {T : ThetaVarietyData k Ω} (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (s : B.ConstantPreservingAut₃ Ω C.F)
    (X : T.M) : (i (DegreeZeroDivisorPushHom i s X) : C.Dv) = B.HDiv.push s (i X : C.Dv) := by
  simp [DegreeZeroDivisorPushHom]

theorem degreeZeroDivisorPushHom_eq {C : Cv k Ω} {T : ThetaVarietyData k Ω} (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (s : B.ConstantPreservingAut₃ Ω C.F)
    (X X₁ : T.M) (h : (i X₁ : C.Dv) = B.HDiv.push s (i X : C.Dv)) : X₁ = DegreeZeroDivisorPushHom i s X := by
  apply i.injective; apply Subtype.ext; rw [h, degreeZeroDivisorPushHom_spec]

theorem degreeZeroDivisorPushHom_inv {C : Cv k Ω} {T : ThetaVarietyData k Ω} (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (s : B.ConstantPreservingAut₃ Ω C.F)
    (X : T.M) : DegreeZeroDivisorPushHom i s (DegreeZeroDivisorPushHom i s.inv X) = X := by
  apply i.injective; apply Subtype.ext
  rw [degreeZeroDivisorPushHom_spec, degreeZeroDivisorPushHom_spec]
  have h : B.HPlace.push s ∘ B.HPlace.push s.inv = id := funext fun V => B.HPlace.push_inv s V
  simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, ← Finsupp.mapDomain_comp, h,
    Finsupp.mapDomain_id]

theorem degreeZeroDivisorPushHom_lam {C : Cv k Ω} {T : ThetaVarietyData k Ω} {L0 : IntermediateField k Ω} {Φ : C.Frm} {d : C.Dv → Ω}
    {η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ} {i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)} (hJ : C.IsJacobianData L0 T Φ d η i)
    (s : B.ConstantPreservingAut₃ Ω C.F) : T.Λ ≤ T.Λ.comap (DegreeZeroDivisorPushHom i s) := by
  intro X hX
  rw [AddSubgroup.mem_comap, hJ.2.2.2.2.1, degreeZeroDivisorPushHom_spec]
  exact B.push_mem_Prin s ((hJ.2.2.2.2.1 X).mp hX)

def JacobianPushHom {C : Cv k Ω} {T : ThetaVarietyData k Ω} {L0 : IntermediateField k Ω} {Φ : C.Frm} {d : C.Dv → Ω}
    {η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ} {i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)} (hJ : C.IsJacobianData L0 T Φ d η i)
    (s : B.ConstantPreservingAut₃ Ω C.F) : ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T :=
  QuotientAddGroup.map T.Λ T.Λ (DegreeZeroDivisorPushHom i s) (degreeZeroDivisorPushHom_lam hJ s)

theorem jacobianPushHom_cl {C : Cv k Ω} {T : ThetaVarietyData k Ω} {L0 : IntermediateField k Ω} {Φ : C.Frm} {d : C.Dv → Ω}
    {η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ} {i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)} (hJ : C.IsJacobianData L0 T Φ d η i)
    (s : B.ConstantPreservingAut₃ Ω C.F) (X : T.M) : JacobianPushHom hJ s (ZarhinThetaJacobians.cl T X) = ZarhinThetaJacobians.cl T (DegreeZeroDivisorPushHom i s X) := rfl

end N

end PadicSections.G.Mv
