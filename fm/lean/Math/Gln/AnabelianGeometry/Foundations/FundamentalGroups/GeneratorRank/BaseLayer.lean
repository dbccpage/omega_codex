import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.GenusTorsionTransport
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem bijective_algebraMap_towerLayerField_top (S : Set (HPlace k L)) :
    Function.Bijective (algebraMap L (towerLayerField (⊤ : Subgroup (towerGaloisGroup₂ k L A l S)))) := by
  haveI : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  refine ⟨(algebraMap L _).injective, fun a => ?_⟩
  have h1 : IntermediateField.fixedField (⊤ : Subgroup (towerGaloisGroup₂ k L A l S)) = ⊥ := by
    rw [← IntermediateField.fixingSubgroup_bot, InfiniteGalois.fixedField_fixingSubgroup]
  have ha : (a : twT k L A l S) ∈ (⊥ : IntermediateField L (twT k L A l S)) := h1 ▸ a.2
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 ha
  exact ⟨c, Subtype.ext hc⟩

def topLayerEquiv (S : Set (HPlace k L)) : L ≃+* towerLayerField (⊤ : Subgroup (towerGaloisGroup₂ k L A l S)) :=
  RingEquiv.ofBijective _ (bijective_algebraMap_towerLayerField_top S)

theorem topLayerEquiv_apply (S : Set (HPlace k L)) (x : L) :
    topLayerEquiv (A := A) (l := l) S x = algebraMap L _ x := rfl

theorem topLayer_genus_and_places (S : Set (HPlace k L)) (hk : IsAlgClosed k) (hF : IsFunField k L)
    (hS : S.Finite) :
    letI := layerConstantAlgebra (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))
    IsFunField k (towerLayerField (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))) ∧
      (layerPlaces₂ (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))).Finite ∧
      (layerPlaces₂ (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))).ncard = S.ncard ∧
      ∀ g : ℤ, IsGenus k L g → IsGenus k (towerLayerField (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))) g := by
  set T1 := (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))
  letI := layerConstantAlgebra T1
  have hsurj := (bijective_algebraMap_towerLayerField_top (A := A) (l := l) S).2
  let e := topLayerEquiv (A := A) (l := l) S
  let π : HPlace k (towerLayerField T1) → HPlace k L := fun W => ⟨W.1.comap (algebraMap L _), fun c => W.2.1 c,
    fun h => by
      apply W.2.2
      ext a
      simp only [ValuationSubring.mem_top, iff_true]
      obtain ⟨b, rfl⟩ := hsurj a
      have hb : b ∈ W.1.comap (algebraMap L (towerLayerField T1)) := by rw [h]; exact ValuationSubring.mem_top b
      exact hb⟩
  have hinj : Function.Injective π := by
    intro W W' h
    apply Subtype.ext
    ext a
    obtain ⟨b, rfl⟩ := hsurj a
    have h' := congrArg Subtype.val h
    exact SetLike.ext_iff.1 h' b
  have hπs : Function.Surjective π := by
    intro V
    refine ⟨⟨V.1.comap e.symm.toRingHom, fun c => ?_, fun h => ?_⟩, ?_⟩
    · change e.symm (e (algebraMap k L c)) ∈ V.1
      rw [RingEquiv.symm_apply_apply]; exact V.2.1 c
    · apply V.2.2
      ext b
      simp only [ValuationSubring.mem_top, iff_true]
      have hb : e b ∈ V.1.comap e.symm.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
      change e.symm (e b) ∈ V.1 at hb
      rwa [RingEquiv.symm_apply_apply] at hb
    · apply Subtype.ext
      ext b
      change e.symm (e b) ∈ V.1 ↔ b ∈ V.1
      rw [RingEquiv.symm_apply_apply]
  have hpre : layerPlaces₂ T1 = π ⁻¹' S := by
    ext W
    constructor
    · rintro ⟨V₀, h, hc⟩
      have : π W = V₀ := Subtype.ext hc
      change π W ∈ S
      rw [this]; exact h
    · intro h
      exact ⟨π W, h, rfl⟩
  refine ⟨?_, ?_, ?_, fun g hg => isGenus_of_ringEquiv₂ (RingEquiv.refl k) e (fun c => rfl) hg⟩
  · haveI := towerLayerField_finiteDimensional T1 isOpen_univ
    haveI : IsScalarTower k L (towerLayerField T1) := IsScalarTower.of_algebraMap_eq' rfl
    exact isFunField_of_finiteDimensional₅ (F := L) hF
  · rw [hpre]; exact hS.preimage hinj.injOn
  · rw [hpre]
    exact Set.ncard_preimage_of_injective_subset_range hinj (by rw [hπs.range_eq]; exact Set.subset_univ _)

end G
end PadicSections

end
