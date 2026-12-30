import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.LinearRelations

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem rationalFormMapExtends_holds : RationalFormMapExtends := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC M C' M' φ hM hadd hsm
  let Wt := {h : M // (h : C.F) ∈ C.FunctionSubfieldOver (k0 K k Ω)}
  let T : (Wt →₀ Ω) →ₗ[Ω] M := Finsupp.linearCombination Ω (fun w : Wt => (w.1 : M))
  let φM : Wt → M' := fun w => ⟨φ w.1, hM w.1 w.1.2 w.2⟩
  let Ψ : (Wt →₀ Ω) →ₗ[Ω] M' := Finsupp.linearCombination Ω φM
  have hker : LinearMap.ker T ≤ LinearMap.ker Ψ := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hc ⊢
    apply Subtype.ext
    have hc' := congrArg Subtype.val hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero] at hc' ⊢
    let e := c.support.equivFin
    have hk := RationalFormExtension.key hp hU hC hadd hsm c.support.card (fun i => c (e.symm i))
      (fun i => (((e.symm i : c.support) : Wt).1 : C.F))
      (fun i => ⟨(((e.symm i : c.support) : Wt).1).2, ((e.symm i : c.support) : Wt).2⟩) (by
        rw [← hc', ← Finset.sum_coe_sort c.support]
        exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl))
    rw [← hk, ← Finset.sum_coe_sort c.support]
    exact (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).symm
  let f : LinearMap.range T →ₗ[Ω] M' :=
    (LinearMap.ker T).liftQ Ψ hker ∘ₗ T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  refine ⟨g, fun h hk => ?_⟩
  have hT : T (Finsupp.single ⟨h, hk⟩ 1) = h := by simp [T]
  have e1 : g h = f ⟨T (Finsupp.single ⟨h, hk⟩ 1), LinearMap.mem_range_self T _⟩ := by
    rw [← hg]
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    rw [hT]
  rw [e1]
  simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Ψ]
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

end PadicSections.G.Mv
