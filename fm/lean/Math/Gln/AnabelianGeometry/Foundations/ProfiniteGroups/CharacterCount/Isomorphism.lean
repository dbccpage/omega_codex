import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CharacterCount.OpenSubgroups

namespace PadicSections
namespace G

theorem CgLiftESubD_card {l : ℕ} {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂]
    [TopologicalSpace G₂] {A : Subgroup G₁} {B : Subgroup G₂} (e : A ≃* B) (he : Continuous e)
    (he' : Continuous e.symm) : Nat.card (CgChar l A) = Nat.card (CgChar l B) := by
  refine Nat.card_congr
    { toFun := fun f => ⟨f.1.comp e.symm.toMonoidHom, ?_⟩
      invFun := fun f => ⟨f.1.comp e.toMonoidHom, ?_⟩
      left_inv := fun f => ?_
      right_inv := fun f => ?_ }
  · have : (((f.1.comp e.symm.toMonoidHom).ker : Subgroup B) : Set B) =
        e.symm ⁻¹' ((f.1.ker : Subgroup A) : Set A) := by
      ext b; exact Iff.rfl
    rw [this]; exact f.2.preimage he'
  · have : (((f.1.comp e.toMonoidHom).ker : Subgroup A) : Set A) =
        e ⁻¹' ((f.1.ker : Subgroup B) : Set B) := by
      ext b; exact Iff.rfl
    rw [this]; exact f.2.preimage he
  · apply Subtype.ext; ext a; simp
  · apply Subtype.ext; ext a; simp

section
variable {G : Type} [Group G] [TopologicalSpace G]

theorem CgLiftESubD_map {l : ℕ} (H : Subgroup G) (K : Subgroup H) (n : ℕ) :
    CgD l K n ↔ CgD l (K.map H.subtype) n := by
  let e : K ≃* (K.map H.subtype) := K.equivMapOfInjective H.subtype H.subtype_injective
  have hv : ∀ k : K, ((e k : G)) = ((k : H) : G) := fun k => rfl
  have he : Continuous e := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  have hemb : Topology.IsEmbedding (fun k : K => ((k : H) : G)) :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have he' : Continuous e.symm := by
    rw [hemb.continuous_iff]
    have : (fun k : K => ((k : H) : G)) ∘ e.symm = fun y : (K.map H.subtype) => (y : G) := by
      funext y
      rw [Function.comp_apply, ← hv, MulEquiv.apply_symm_apply]
    rw [this]; exact continuous_subtype_val
  unfold CgD
  rw [CgLiftESubD_card e he he']

end

end G
end PadicSections
