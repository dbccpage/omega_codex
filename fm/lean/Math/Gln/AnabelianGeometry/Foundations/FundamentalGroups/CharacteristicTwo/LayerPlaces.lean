import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceRestriction
import Gln.AnabelianGeometry.Foundations.Curves.ConstantField.SubtypeEquivalence

noncomputable section

namespace PadicSections
namespace G

open B

theorem isAlgebraic_fixedLayer_maximalProL {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) (hA : Algebra.IsAlgebraic L A) (H : Subgroup (fullTowerGaloisGroup k L A l)) :
    Algebra.IsAlgebraic (fixedLayer H) (maximalProLExtension k L A l) := by
  have h1 : Algebra.IsAlgebraic L (maximalProLExtension k L A l) :=
    ⟨fun x => (isAlgebraic_algHom_iff (maximalProLExtension k L A l).val Subtype.val_injective).1
      (hA.isAlgebraic (x : A))⟩
  exact Algebra.IsAlgebraic.tower_top (K := L) _

theorem layerConstant_mem_comap_place {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} (H : Subgroup (fullTowerGaloisGroup k L A l)) (W : fullTowerPlace k L A l) (c : fullTowerLayerConstants (fixedLayer H)) :
    algebraMap (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) c ∈ W.1.comap (fixedLayer H).val.toRingHom := by
  obtain ⟨a, ha⟩ := c.2
  rw [ValuationSubring.mem_comap]
  show (((c : fixedLayer H)) : maximalProLExtension k L A l) ∈ W.1
  rw [← ha]
  exact W.2.2 a

theorem comap_place_contains_constants_ne_top {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} (hA : Algebra.IsAlgebraic L A) (H : Subgroup (fullTowerGaloisGroup k L A l)) (W : fullTowerPlace k L A l) :
    (∀ c : fullTowerLayerConstants (fixedLayer H), algebraMap (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) c ∈
        W.1.comap (fixedLayer H).val.toRingHom) ∧ W.1.comap (fixedLayer H).val.toRingHom ≠ ⊤ := by
  have := isAlgebraic_fixedLayer_maximalProL l hA H
  refine ⟨layerConstant_mem_comap_place H W, fun h => W.2.1 ((comap_valuationSubring_eq_top_iff (E := fixedLayer H) W.1).1 h)⟩

theorem layerPlaceLiesUnder_holds : LayerPlaceLiesUnder := by
  intro p l k L A _ _ _ _ _ _ _ _ _ H _ V
  obtain ⟨W, hW⟩ := exists_valuationSubring_comap_eq₁₃ (E := fixedLayer H) (L := maximalProLExtension k L A l) V.1
  refine ⟨⟨W, fun h => V.2.2 ?_, fun c => ?_⟩, hW⟩
  · rw [← hW, h]; ext x; simp
  · have hc := V.2.1 ⟨_, ⟨c, rfl⟩⟩
    rw [← hW, ValuationSubring.mem_comap] at hc
    exact hc

theorem exists_layer_place_bijection {p l : ℕ} {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l)
    (h : towerPairHypotheses p l k L A k' L' A' al)
    (hc : ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) → ∀ W W₂ : fullTowerPlace k L A l,
      (W.1.comap (fixedLayer H).val.toRingHom = W₂.1.comap (fixedLayer H).val.toRingHom ↔
        (be W).1.comap (fixedLayer (partnerSubgroup₂ al H)).val.toRingHom =
          (be W₂).1.comap (fixedLayer (partnerSubgroup₂ al H)).val.toRingHom))
    (H : Subgroup (fullTowerGaloisGroup k L A l)) (hHo : IsOpen (H : Set (fullTowerGaloisGroup k L A l))) :
    ∃ β : layerPlace H ≃ layerPlace (partnerSubgroup₂ al H),
      ∀ (W : fullTowerPlace k L A l) (V : layerPlace H), liesOverLayerPlace H W V → liesOverLayerPlace (partnerSubgroup₂ al H) (be W) (β V) := by
  obtain ⟨hp, hl, hlp, hs1, hs2, -, -⟩ := h
  have hHo' := isOpen_partnerSubgroup_of_isOpen al H hHo
  have hA1 : Algebra.IsAlgebraic L A := hs1.2.2.2.2.1
  have hA2 : Algebra.IsAlgebraic L' A' := hs2.2.2.2.2.1
  obtain ⟨β, hβ⟩ := exists_subtype_equiv_of_compatible_equiv (fun W : fullTowerPlace k L A l => W.1.comap (fixedLayer H).val.toRingHom)
    (fun W : fullTowerPlace k' L' A' l => W.1.comap (fixedLayer (partnerSubgroup₂ al H)).val.toRingHom) be
    (fun x => (∀ c : fullTowerLayerConstants (fixedLayer H), algebraMap (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) c ∈ x) ∧ x ≠ ⊤)
    (fun y => (∀ c : fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H)),
      algebraMap (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (fixedLayer (partnerSubgroup₂ al H)) c ∈ y) ∧ y ≠ ⊤)
    (fun x hx => by
      obtain ⟨W, hW⟩ := layerPlaceLiesUnder_holds p l k L A hp hl hlp hs1 H hHo ⟨x, hx⟩
      exact ⟨W, hW⟩)
    (fun y hy => by
      obtain ⟨W, hW⟩ := layerPlaceLiesUnder_holds p l k' L' A' hp hl hlp hs2 (partnerSubgroup₂ al H) hHo' ⟨y, hy⟩
      exact ⟨W, hW⟩)
    (fun W _ => comap_place_contains_constants_ne_top hA2 (partnerSubgroup₂ al H) (be W))
    (fun W _ => comap_place_contains_constants_ne_top hA1 H (be.symm W))
    (fun V W => hc H hHo V W)
  exact ⟨β, fun W V hW => (hβ W V hW.symm).symm⟩

theorem inducedLayerPlaceBijection_holds : InducedLayerPlaceBijection := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be _ h _ _ ha H hHo
  exact exists_layer_place_bijection al be h ha.1 H hHo

end G
end PadicSections

end
