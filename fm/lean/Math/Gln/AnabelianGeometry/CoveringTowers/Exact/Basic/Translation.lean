import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Characters
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Surface

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Characters Topology

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} (Φ : Extension (SurfaceGroup p g) G)

@[simp]
theorem translation_mk (x : Φ.kernel) : translation Φ (Layer.mk _ x) = act x.1 := by
  have h := (Layer.mk_eq_mk_iff (x := Quotient.out (Layer.mk _ x)) (y := x)).1 (Quotient.out_eq _)
  refine LinearMap.ext fun s => ?_
  rw [← act_of_mem (act x.1 s) h, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
  rfl

@[simp]
theorem translation_one : translation Φ 1 = 1 := (translation_mk Φ 1).trans (map_one _)

theorem translation_mul (x y : Layer Φ.kernel) :
    translation Φ (x * y) = translation Φ x * translation Φ y := by
  obtain ⟨x, rfl⟩ := Layer.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Layer.mk_surjective _ y
  rw [← map_mul, translation_mk, translation_mk, translation_mk, Subgroup.coe_mul, map_mul]

def translationHom : Representation (ZMod p) (Layer Φ.kernel) (DualModule Φ) :=
  ⟨⟨translation Φ, translation_one Φ⟩, translation_mul Φ⟩

@[simp]
theorem coe_translationHom : ⇑(translationHom Φ) = translation Φ := rfl

theorem translation_translation (x y : Layer Φ.kernel) (s : DualModule Φ) :
    translation Φ x (translation Φ y s) = translation Φ (x * y) s := by
  rw [translation_mul]; rfl

@[simp]
theorem translation_inv_self (x : Layer Φ.kernel) (s : DualModule Φ) :
    translation Φ x⁻¹ (translation Φ x s) = s := (translationHom Φ).inv_self_apply x s

@[simp]
theorem translation_self_inv (x : Layer Φ.kernel) (s : DualModule Φ) :
    translation Φ x (translation Φ x⁻¹ s) = s := (translationHom Φ).self_inv_apply x s

theorem translation_commute (x y : Layer Φ.kernel) : Commute (translation Φ x) (translation Φ y) :=
  (Commute.all x y).map (translationHom Φ)

theorem act_translation (e : Φ.group) (x : Layer Φ.kernel) (s : DualModule Φ) :
    act e (translation Φ x s) = translation Φ (layerAction Φ e x) (act e s) := by
  obtain ⟨x, rfl⟩ := Layer.mk_surjective _ x
  simp

theorem isLocallyConstant_translation (s : DualModule Φ) :
    IsLocallyConstant fun x => translation Φ x s := fun A => by
  rw [← (Layer.isOpenQuotientMap_mk Φ.kernel).isQuotientMap.isOpen_preimage, Set.preimage_preimage]
  simp only [translation_mk]
  exact (s.isLocallyConstant_act A).preimage continuous_subtype_val

theorem eventually_translation_eq (s : DualModule Φ) : ∀ᶠ x in 𝓝 1, translation Φ x s = s := by
  simpa using (isLocallyConstant_translation Φ s).eventually_eq 1

theorem exists_openNormal_translation_eq {S : Set (DualModule Φ)} (hS : S.Finite) :
    ∃ N : OpenNormalSubgroup (Layer Φ.kernel), ∀ x ∈ N, ∀ s ∈ S, translation Φ x s = s :=
  Tower.Profinite.exists_openNormal_subset (hS.eventually_all.2 fun s _ => eventually_translation_eq Φ s)

variable {Φ} {L : Subgroup Φ.group} {s η : DualModule Φ}

theorem mem_fixedSpace : s ∈ fixedSpace Φ L ↔ ∀ x ∈ L, act x s = s :=
  Subtype.forall (q := fun x : L => act x.1 s = s)

namespace IsDeep

variable {S S' : Finset (DualModule Φ)} (h : IsDeep Φ S L η)

include h

theorem mono (hS : S' ⊆ S) : IsDeep Φ S' L η :=
  { h with
    annihilator := fun a ha hη s hs => h.annihilator a ha hη s (hS hs)
    stabilizer := fun x hx hη => h.stabilizer x hx (Submodule.span_mono (Finset.coe_subset.2 hS) hη) }

theorem mem_fixedSpace_of_mem (hs : s ∈ S) : s ∈ fixedSpace Φ L :=
  Exact.mem_fixedSpace.2 fun x hx => sub_eq_zero.1 <|
    h.annihilator (act x - 1) (sub_mem (Submodule.subset_span ⟨_, translation_mk Φ ⟨x, h.isOpenIn.le hx⟩⟩)
      (Submodule.subset_span ⟨1, translation_one Φ⟩))
      (sub_eq_zero.2 (Exact.mem_fixedSpace.1 h.mem_fixedSpace x hx)) s hs

theorem mem_iff {x : Φ.group} : x ∈ L ↔ x ∈ Φ.kernel ∧ act x η = η :=
  ⟨fun hx => ⟨h.isOpenIn.le hx, Exact.mem_fixedSpace.1 h.mem_fixedSpace x hx⟩,
    fun hx => h.stabilizer x hx.1 (by simp [hx.2])⟩

end IsDeep

end MainClauses.AnabelianReciprocity.Tower.Exact
