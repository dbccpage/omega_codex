import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.ModelStatements
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.NonTorsionSum

noncomputable section

open Classical

namespace PadicSections.G.InverseAutomorphismPush

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B

theorem kAut_inv_inv {K F : Type} [Field K] [Field F] [Algebra K F] (s : B.ConstantPreservingAut₃ K F) : s.inv.inv = s := by
  cases s; rfl

section R
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem gM_inv' {C : Cv k Ω} {T : ThetaVarietyData k Ω} (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (s : B.ConstantPreservingAut₃ Ω C.F) (X : T.M) :
    DegreeZeroDivisorPushHom i s.inv (DegreeZeroDivisorPushHom i s X) = X := by
  have := degreeZeroDivisorPushHom_inv i s.inv X
  rwa [kAut_inv_inv] at this

def rm {C : Cv k Ω} {T₀ : ThetaVarietyData k Ω} {Φ : C.Frm} {d : C.Dv → Ω} {η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ}
    {i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)} (hJ : C.IsJacobianData (k0 k k Ω) T₀ Φ d η i) (s : B.ConstantPreservingAut₃ Ω C.F) {T : ThetaVarietyData k Ω} {r : ℕ}
    (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) : ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T :=
  ∑ t, ((ι t).comp (JacobianPushHom hJ s)).comp (pr t)

theorem powerAutomorphism_apply {C : Cv k Ω} {T₀ : ThetaVarietyData k Ω} {Φ : C.Frm} {d : C.Dv → Ω} {η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ}
    {i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)} (hJ : C.IsJacobianData (k0 k k Ω) T₀ Φ d η i) (s : B.ConstantPreservingAut₃ Ω C.F) {T : ThetaVarietyData k Ω} {r : ℕ}
    (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (y : ZarhinThetaJacobians.ThetaQuotientGroup T) :
    rm hJ s ι pr y = ∑ t, ι t (JacobianPushHom hJ s (pr t y)) := by
  simp [rm, AddMonoidHom.finset_sum_apply]

theorem jacobianPushHom_inv_apply {C : Cv k Ω} {T₀ : ThetaVarietyData k Ω} {Φ : C.Frm} {d : C.Dv → Ω} {η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ}
    {i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)} (hJ : C.IsJacobianData (k0 k k Ω) T₀ Φ d η i) (s : B.ConstantPreservingAut₃ Ω C.F) (y : ZarhinThetaJacobians.ThetaQuotientGroup T₀) :
    JacobianPushHom hJ s.inv (JacobianPushHom hJ s y) = y := by
  obtain ⟨X, rfl⟩ := QuotientAddGroup.mk_surjective y
  show ZarhinThetaJacobians.cl T₀ (DegreeZeroDivisorPushHom i s.inv (DegreeZeroDivisorPushHom i s X)) = ZarhinThetaJacobians.cl T₀ X
  rw [gM_inv']

theorem powerAutomorphism_inv_apply {C : Cv k Ω} {T₀ : ThetaVarietyData k Ω} {Φ : C.Frm} {d : C.Dv → Ω} {η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ}
    {i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)} (hJ : C.IsJacobianData (k0 k k Ω) T₀ Φ d η i) (s : B.ConstantPreservingAut₃ Ω C.F) {T : ThetaVarietyData k Ω} {r : ℕ}
    (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (hPw : Pw k T₀ T ι pr)
    (y : ZarhinThetaJacobians.ThetaQuotientGroup T) : rm hJ s.inv ι pr (rm hJ s ι pr y) = y := by
  rw [powerAutomorphism_apply, powerAutomorphism_apply]
  conv_rhs => rw [← hPw.2.2 y]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  simp only [map_sum, hPw.2.1, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact jacobianPushHom_inv_apply hJ s _

def re {C : Cv k Ω} {T₀ : ThetaVarietyData k Ω} {Φ : C.Frm} {d : C.Dv → Ω} {η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ}
    {i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)} (hJ : C.IsJacobianData (k0 k k Ω) T₀ Φ d η i) (s : B.ConstantPreservingAut₃ Ω C.F) {T : ThetaVarietyData k Ω} {r : ℕ}
    (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (hPw : Pw k T₀ T ι pr) :
    ZarhinThetaJacobians.ThetaQuotientGroup T ≃+ ZarhinThetaJacobians.ThetaQuotientGroup T where
  toFun := rm hJ s ι pr
  invFun := rm hJ s.inv ι pr
  left_inv y := powerAutomorphism_inv_apply hJ s ι pr hPw y
  right_inv y := by
    have := powerAutomorphism_inv_apply hJ s.inv ι pr hPw y
    rwa [kAut_inv_inv] at this
  map_add' := map_add _

end R

end PadicSections.G.InverseAutomorphismPush
