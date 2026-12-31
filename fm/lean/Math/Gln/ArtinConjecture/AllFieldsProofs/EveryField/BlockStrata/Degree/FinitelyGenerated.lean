import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.Defs
import Gln.ArtinConjecture.AllFields.Chains.Syzygy
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open ArtinAllFields.Ch

variable {R Δ I A : Type} [CommRing R] [Group Δ] [AddCommGroup A] [Module R A]

theorem exactAt_of_fg (Φ : Sys R Δ I A) (v : Φ.Valid) (n : ℤ)
    (h : ∀ Γ : Subgroup Δ, Γ.FG → ExactAt (Φ.res Γ.subtype).Ch n) : ExactAt Φ.Ch n := by
  obtain ⟨τ, k⟩ := Syzygy₂.exists_cover v
  obtain ⟨π, c⟩ := k (MonoidHom.id Δ) Function.injective_id
  choose π' c' using fun Γ : Subgroup Δ => k Γ.subtype Γ.subtype_injective
  have mono (Γ Γ' : Subgroup Δ) (le : Γ ≤ Γ') (z) (e : π' Γ z = 0) : π' Γ' z = 0 :=
    (c' Γ).ker (π' Γ').toAddMonoidHom (fun g x => (c' Γ').inv (Subgroup.inclusion le g) x) z e
  let U : AddSubgroup (Φ.res (⊥ : Subgroup Δ).subtype).Ch :=
    { carrier := {z | ∃ Γ : Subgroup Δ, Γ.FG ∧ π' Γ z = 0}
      zero_mem' := ⟨⊥, Subgroup.fg_iff _ |>.2 ⟨∅, by simp, Set.finite_empty⟩, map_zero _⟩
      add_mem' := by
        rintro a b ⟨Γ, f, e⟩ ⟨Γ', f', e'⟩
        exact ⟨Γ ⊔ Γ', f.sup f', by rw [map_add, mono _ _ le_sup_left a e, mono _ _ le_sup_right b e', add_zero]⟩
      neg_mem' := by
        rintro a ⟨Γ, f, e⟩
        exact ⟨Γ, f, by rw [map_neg, e, neg_zero]⟩ }
  intro x mx cl
  obtain ⟨y, my, rfl⟩ := c.lift mx
  have dead : QuotientAddGroup.mk' U (DifferentialGrading.d y) = 0 := by
    refine c.ker (QuotientAddGroup.mk' U) (fun g z => ?_) _ ((c.hom.comm y).symm.trans cl)
    rw [← sub_eq_zero, ← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    refine ⟨Subgroup.zpowers g, Subgroup.fg_iff _ |>.2 ⟨{g}, (Subgroup.zpowers_eq_closure g).symm, Set.finite_singleton g⟩, ?_⟩
    rw [map_sub, sub_eq_zero]
    exact (c' _).inv ⟨g, Subgroup.mem_zpowers g⟩ z
  obtain ⟨Γ, f, e⟩ := (QuotientAddGroup.eq_zero_iff _).1 dead
  obtain ⟨w, hw⟩ := h Γ f (π' Γ y) (by simpa using (c' Γ).hom.deg my) (((c' Γ).hom.comm y).trans e)
  obtain ⟨w, rfl⟩ := (c' Γ).surj w
  have z : π (DifferentialGrading.d w - y) = 0 := (c' Γ).ker π.toAddMonoidHom (fun g z => c.inv (g : Δ) z) _
    (by rw [map_sub, ← (c' Γ).hom.comm, hw, sub_self])
  exact ⟨π w, (c.hom.comm w).trans (sub_eq_zero.1 ((map_sub π _ _).symm.trans z))⟩

theorem homologyBound_of_fg (Φ : Sys R Δ I A) (v : Φ.Valid) (L : ℕ)
    (h : ∀ Γ : Subgroup Δ, Γ.FG → HBound (Φ.res Γ.subtype) L) : HBound Φ L :=
  fun n l => exactAt_of_fg Φ v n fun Γ f => h Γ f n l

end ArtinAllFieldsProofs.StrataBlockAnnihilation
