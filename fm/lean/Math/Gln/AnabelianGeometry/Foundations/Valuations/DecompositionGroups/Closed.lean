import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Cusps.Conjugacy
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Cusps.InertiaCriterion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open IntermediateField

variable {K : Type} [Field K]

theorem isOpen_setOf_symm_apply_mem (W : Set (HE.Cl K)) (a : HE.Cl K) : IsOpen {g : HE.GK K | g.symm a ∈ W} := by
  rw [isOpen_iff_forall_mem_open]
  intro g₀ hg₀
  set b := g₀.symm a with hb
  have hI : IsIntegral K b := Algebra.IsIntegral.isIntegral b
  haveI : FiniteDimensional K K⟮b⟯ := IntermediateField.adjoin.finiteDimensional hI
  have hU := (K⟮b⟯).fixingSubgroup_isOpen
  refine ⟨(fun g => g₀⁻¹ * g) ⁻¹' (K⟮b⟯.fixingSubgroup : Set (HE.GK K)), ?_, ?_, ?_⟩
  · intro g hg
    have hfix : (g₀⁻¹ * g) b = b :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg b (IntermediateField.mem_adjoin_simple_self K b)
    show g.symm a ∈ W
    have e : g.symm a = b := by
      have h2 : g b = a := by
        have := congrArg g₀ hfix
        rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv] at this
        simpa [hb] using this
      rw [← h2, AlgEquiv.symm_apply_apply]
    rw [e]; exact hg₀
  · exact hU.preimage (continuous_const.mul continuous_id)
  · simp only [Set.mem_preimage, inv_mul_cancel]
    exact Subgroup.one_mem _

theorem isClosed_setOf_act_eq (u u' : ValuationSubring (HE.Cl K)) : IsClosed {g : HE.GK K | HE.act g u = u'} := by
  have e : {g : HE.GK K | HE.act g u = u'} = ⋂ a : HE.Cl K, {g : HE.GK K | (g.symm a ∈ (u : Set (HE.Cl K)) ↔ a ∈ u')} := by
    ext g
    simp only [Set.mem_iInter]
    constructor
    · intro h a; rw [← h]; rfl
    · intro h; ext a; exact h a
  rw [e]
  refine isClosed_iInter fun a => ?_
  by_cases ha : a ∈ u'
  · have : {g : HE.GK K | (g.symm a ∈ (u : Set (HE.Cl K)) ↔ a ∈ u')} = {g | g.symm a ∈ (u : Set (HE.Cl K))ᶜ}ᶜ := by
      ext g; simp [ha]
    rw [this]; exact (isOpen_setOf_symm_apply_mem _ a).isClosed_compl
  · have : {g : HE.GK K | (g.symm a ∈ (u : Set (HE.Cl K)) ↔ a ∈ u')} = {g | g.symm a ∈ (u : Set (HE.Cl K))}ᶜ := by
      ext g; simp [ha]
    rw [this]; exact (isOpen_setOf_symm_apply_mem _ a).isClosed_compl

end AffineCurveCorrespondences
end G
end PadicSections
