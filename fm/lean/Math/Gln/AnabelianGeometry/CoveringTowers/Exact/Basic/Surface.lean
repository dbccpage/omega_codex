import Gln.AnabelianGeometry.CoveringTowers.Exact.Members.Defs
import Gln.AnabelianGeometry.CoveringTowers.Surface.Layers

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Tower.Profinite Function

variable {p g : ℕ} {G : ProfiniteGrp.{0}} (Φ : Extension (SurfaceGroup p g) G)

instance isProP_kernel : IsProP p Φ.kernel :=
  .of_surjective p _ (ontoRange_surjective _ Φ.range_embedding)

instance isTopologicallyFG_kernel : IsTopologicallyFG Φ.kernel :=
  .of_surjective _ (ontoRange_surjective _ Φ.range_embedding)

theorem derived_kernel_le (k : ℕ) : derived Φ.kernel k ≤ Φ.kernel := derived_le Φ.isClosed_kernel k

theorem isClosed_derived_kernel (k : ℕ) : IsClosed (derived Φ.kernel k : Set Φ.group) :=
  isClosed_derived Φ.isClosed_kernel k

instance compactSpace_derived_kernel (k : ℕ) : CompactSpace (derived Φ.kernel k) :=
  compactSpace_of_isClosed (isClosed_derived_kernel Φ k)

instance isProP_derived_kernel (k : ℕ) : IsProP p (derived Φ.kernel k) :=
  .of_le p (derived_kernel_le Φ k)

def generator (i : Fin g ⊕ Fin g) : Φ.kernel := ontoRange _ Φ.range_embedding (SurfaceGroup.gen p g i)

theorem topologicallyGenerates_generator : TopologicallyGenerates (Set.range (generator Φ)) :=
  (SurfaceGroup.topologicallyGenerates p g).range_comp _ (ontoRange_surjective _ _)

theorem isBasis_generator [Fact p.Prime] : IsBasis p fun i => Layer.mk _ (generator Φ i) :=
  SurfaceGroup.isBasis_layer Φ.range_embedding
    (((MonoidHom.ker_eq_bot_iff _).2 Φ.embedding_injective).trans_le bot_le)

instance isFree_layer_kernel [Fact p.Prime] : IsFree p (Layer Φ.kernel) := (isBasis_generator Φ).isFree

@[simp]
theorem layerAction_mk (e : Φ.group) (x : Φ.kernel) :
    layerAction Φ e (Layer.mk _ x) = Layer.mk _ (MulAut.conjNormal e x) := rfl

theorem layerAction_eq_act (e : Φ.group) :
    layerAction Φ e = Layer.act Φ.kernel ⟨e, Subgroup.le_normalizer_of_normal (Subgroup.mem_top e)⟩ := rfl

theorem layerAction_of_mem {e : Φ.group} (he : e ∈ Φ.kernel) : layerAction Φ e = .id _ := by
  rw [layerAction_eq_act, Layer.act_of_mem he]

@[simp]
theorem layerAction_one : layerAction Φ 1 = .id _ := layerAction_of_mem Φ (one_mem _)

theorem layerAction_mul (e e' : Φ.group) :
    layerAction Φ (e * e') = (layerAction Φ e).comp (layerAction Φ e') :=
  (Layer.conjugate_comp ..).symm

theorem layerAction_layerAction (e e' : Φ.group) (x : Layer Φ.kernel) :
    layerAction Φ e (layerAction Φ e' x) = layerAction Φ (e * e') x := by
  rw [layerAction_mul]; rfl

@[simp]
theorem layerAction_inv_self (e : Φ.group) (x : Layer Φ.kernel) :
    layerAction Φ e⁻¹ (layerAction Φ e x) = x := by
  rw [layerAction_layerAction, inv_mul_cancel, layerAction_one]; rfl

@[simp]
theorem layerAction_self_inv (e : Φ.group) (x : Layer Φ.kernel) :
    layerAction Φ e (layerAction Φ e⁻¹ x) = x := by
  rw [layerAction_layerAction, mul_inv_cancel, layerAction_one]; rfl

theorem layerAction_bijective (e : Φ.group) : Bijective (layerAction Φ e) := by
  rw [layerAction_eq_act]; exact Layer.act_bijective _

theorem layerAction_eq_id_iff_commutator_mem {e : Φ.group} :
    layerAction Φ e = .id _ ↔ ∀ x ∈ Φ.kernel, e * x * e⁻¹ * x⁻¹ ∈ derived Φ.kernel 1 := by
  rw [layerAction_eq_act, Layer.act_eq_id_iff]

theorem continuous_layerAction : Continuous fun z : Φ.group × Layer Φ.kernel => layerAction Φ z.1 z.2 := by
  simp only [layerAction_eq_act]
  exact (Layer.continuous_act Φ.kernel).comp₂ (continuous_fst.subtype_mk _) continuous_snd

namespace Setting

variable [Fact p.Prime] {Φ} {ρ : FullRepresentation p g G} (h : Setting ρ Φ)

include h

theorem two_le : 2 ≤ g := Nat.le_of_succ_le h.genus

theorem ne_two : p ≠ 2 := by have := h.genus; have := h.prime; omega

end Setting

end MainClauses.AnabelianReciprocity.Tower.Exact
