import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

open scoped Topology

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem absoluteGaloisGroup_finiteIndex_of_isOpen {K : Type} [Field K] (N : Subgroup (HE.GK K))
    (hN : IsOpen (N : Set (HE.GK K))) : N.FiniteIndex := by
  have h1 : (N : Set (HE.GK K)) ∈ 𝓝 (1 : HE.GK K) := hN.mem_nhds N.one_mem
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff K (HE.Cl K) _).1 h1
  have : Module.Finite K E := hE
  let f : HE.GK K ⧸ E.fixingSubgroup → (E →ₐ[K] HE.Cl K) := fun q =>
    Quotient.liftOn' q (fun σ => (σ : HE.Cl K →ₐ[K] HE.Cl K).comp E.val) (by
      intro σ τ h
      rw [QuotientGroup.leftRel_apply, IntermediateField.mem_fixingSubgroup_iff] at h
      ext x
      have hx := h x x.2
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      have : σ (σ⁻¹ (τ x)) = σ x := by
        rw [show σ⁻¹ (τ x) = (σ⁻¹ * τ) x from rfl, hx]
      simpa using this.symm)
  have hf : Function.Injective f := by
    intro q1 q2 h
    induction q1 using QuotientGroup.induction_on with | H σ => ?_
    induction q2 using QuotientGroup.induction_on with | H τ => ?_
    rw [QuotientGroup.eq, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have := congrArg (fun φ : E →ₐ[K] HE.Cl K => φ ⟨x, hx⟩) h
    simp only [f] at this
    change σ x = τ x at this
    show σ⁻¹ (τ x) = x
    rw [← this]; simp
  have : Finite (HE.GK K ⧸ E.fixingSubgroup) := Finite.of_injective f hf
  have : E.fixingSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.finiteIndex_of_le (fun g hg => hsub hg)

end FunctionFieldLFunctionRoots
end G
end PadicSections
