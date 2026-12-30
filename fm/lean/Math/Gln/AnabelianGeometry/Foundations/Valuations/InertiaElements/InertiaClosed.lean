import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaElements.TameInertiaReduction

noncomputable section

namespace PadicSections
namespace G
namespace InertiaGroupClosed

variable {C : Type} [Field C]

def sub (w : ValuationSubring (HE.Cl C)) : Subgroup (HE.GK C) where
  carrier := {g | HE.InertAt g w}
  one_mem' := ⟨fun a => by simp, fun a _ => by simp⟩
  mul_mem' := by
    intro g k hg hk
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · show g (k a) ∈ w ↔ a ∈ w
      rw [hg.1, hk.1]
    · show w.valuation (g (k a) - a) < 1
      have hka : k a ∈ w := (hk.1 a).2 ha
      have : g (k a) - a = (g (k a) - k a) + (k a - a) := by ring
      rw [this]
      exact Valuation.map_add_lt _ (hg.2 _ hka) (hk.2 _ ha)
  inv_mem' := by
    intro g hg
    have key : ∀ a, g⁻¹ a ∈ w ↔ a ∈ w := by
      intro a
      have := hg.1 (g⁻¹ a)
      rw [← this]
      show g (g.symm a) ∈ w ↔ _
      simp
    refine ⟨key, fun a ha => ?_⟩
    have hb : g⁻¹ a ∈ w := (key a).2 ha
    have h1 := hg.2 _ hb
    have e : g (g⁻¹ a) = a := by show g (g.symm a) = a; simp
    rw [e, ← Valuation.map_neg] at h1
    simpa using h1

theorem isOpen_pred (a : HE.Cl C) (Q : HE.Cl C → Prop) :
    IsOpen {g : HE.GK C | Q (g a)} := by
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  have hint : IsIntegral C a := Algebra.IsIntegral.isIntegral a
  have := IntermediateField.adjoin.finiteDimensional hint
  have hO := IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin C {a})
  refine ⟨(fun k => g⁻¹ * k) ⁻¹' ((IntermediateField.adjoin C {a}).fixingSubgroup : Set (HE.GK C)),
    ?_, hO.preimage (continuous_const.mul continuous_id), ?_⟩
  · intro k hk
    have h1 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hk a
      (IntermediateField.mem_adjoin_simple_self C a)
    have h2 : k a = g a := by
      have := congrArg g h1
      simpa [AlgEquiv.mul_apply] using this
    show Q (k a)
    rw [h2]; exact hg
  · show g⁻¹ * g ∈ (IntermediateField.adjoin C {a}).fixingSubgroup
    rw [inv_mul_cancel]; exact one_mem _

theorem isClosed_pred (a : HE.Cl C) (Q : HE.Cl C → Prop) :
    IsClosed {g : HE.GK C | Q (g a)} := by
  rw [← isOpen_compl_iff]
  exact isOpen_pred a (fun b => ¬ Q b)

theorem isClosed_sub (w : ValuationSubring (HE.Cl C)) :
    IsClosed ((sub w : Subgroup (HE.GK C)) : Set (HE.GK C)) := by
  have e : ((sub w : Subgroup (HE.GK C)) : Set (HE.GK C)) =
      (⋂ a, {g : HE.GK C | (g a ∈ w ↔ a ∈ w)}) ∩
        ⋂ a, {g : HE.GK C | a ∈ w → w.valuation (g a - a) < 1} := by
    ext g; simp [sub, HE.InertAt]
  rw [e]
  exact (isClosed_iInter fun a => isClosed_pred a (fun b => (b ∈ w ↔ a ∈ w))).inter
    (isClosed_iInter fun a => isClosed_pred a (fun b => a ∈ w → w.valuation (b - a) < 1))

end InertiaGroupClosed

theorem inertiaGroupClosed_holds : InertiaGroupClosed := by
  intro C _ w g hg y hy
  have h1 : (Subgroup.zpowers g : Set (HE.GK C)) ⊆ (InertiaGroupClosed.sub w : Set (HE.GK C)) :=
    (Subgroup.zpowers_le.2 hg)
  exact (InertiaGroupClosed.isClosed_sub w).closure_subset_iff.2 h1 hy

end G
end PadicSections
