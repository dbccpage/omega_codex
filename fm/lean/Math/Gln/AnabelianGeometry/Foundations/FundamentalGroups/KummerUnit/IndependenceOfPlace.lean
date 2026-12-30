import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerUnit.RestrictionOfPlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerUnit.OneUnitAllPlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceRestriction
import Gln.AnabelianGeometry.Foundations.Curves.ConstantField.SubtypeEquivalence

noncomputable section

namespace PadicSections
namespace G

open B

section One
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem localUnitsAgree_alg (hA : Algebra.IsAlgebraic L A) (H : Subgroup (fullTowerGaloisGroup k L A l)) :
    Algebra.IsAlgebraic (fixedLayer H) (maximalProLExtension k L A l) := by
  have h1 : Algebra.IsAlgebraic L (maximalProLExtension k L A l) :=
    ⟨fun x => (isAlgebraic_algHom_iff (maximalProLExtension k L A l).val Subtype.val_injective).1
      (hA.isAlgebraic (x : A))⟩
  exact Algebra.IsAlgebraic.tower_top (K := L) _

theorem localUnitsAgree_down (hA : Algebra.IsAlgebraic L A) (H : Subgroup (fullTowerGaloisGroup k L A l))
    (W : fullTowerPlace k L A l) :
    (∀ c : fullTowerLayerConstants (fixedLayer H), algebraMap (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) c ∈
        W.1.comap (fixedLayer H).val.toRingHom) ∧ W.1.comap (fixedLayer H).val.toRingHom ≠ ⊤ := by
  have := localUnitsAgree_alg hA H
  refine ⟨fun c => ?_, fun h => W.2.1 ((comap_valuationSubring_eq_top_iff (E := fixedLayer H) W.1).1 h)⟩
  obtain ⟨a, ha⟩ := c.2
  rw [ValuationSubring.mem_comap]
  show (((c : fixedLayer H)) : maximalProLExtension k L A l) ∈ W.1
  rw [← ha]
  exact W.2.2 a

theorem localUnitsAgree_up (H : Subgroup (fullTowerGaloisGroup k L A l)) (V : layerPlace H) :
    ∃ W : fullTowerPlace k L A l, liesOverLayerPlace H W V := by
  obtain ⟨W, hW⟩ := exists_valuationSubring_comap_eq₁₃ (E := fixedLayer H) (L := maximalProLExtension k L A l) V.1
  refine ⟨⟨W, fun h => V.2.2 ?_, fun c => ?_⟩, hW⟩
  · rw [← hW, h]; ext x; simp
  · have hc := V.2.1 ⟨_, ⟨c, rfl⟩⟩
    rw [← hW, ValuationSubring.mem_comap] at hc
    exact hc

theorem localUnitsAgree_unifNe {K F : Type} [Field K] [Field F] [Algebra K F] (V : HPlace K F)
    (t : F) (ht : IsUnif V t) : t ≠ 0 := by
  intro h0
  subst h0
  apply V.2.2
  ext x
  simp only [ValuationSubring.mem_top, iff_true]
  by_contra hx
  have hxi : x⁻¹ ∈ V.1 := (V.1.mem_or_inv_mem x).resolve_left hx
  have hx0 : x ≠ 0 := fun h => hx (h ▸ V.1.zero_mem)
  have hlt : V.1.valuation x⁻¹ < 1 := by
    rw [(PadicSections.K.S3ValT.vlt F V.1 x⁻¹)]
    right; rw [inv_inv]; exact hx
  have := ht.2 _ hlt
  rw [map_zero, le_zero_iff, map_eq_zero] at this
  exact hx0 (inv_eq_zero.1 this)

end One

section Two
variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

theorem localUnitsAgree_beta (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l)
    (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l) (hA1 : Algebra.IsAlgebraic L A)
    (hA2 : Algebra.IsAlgebraic L' A') (hb : matchesPlacesByInertia al be)
    (H : Subgroup (fullTowerGaloisGroup k L A l)) (hH : IsOpen (H : Set (fullTowerGaloisGroup k L A l))) :
    ∃ β : layerPlace H ≃ layerPlace (partnerSubgroup₂ al H),
      ∀ (W : fullTowerPlace k L A l) (V : layerPlace H), liesOverLayerPlace H W V → liesOverLayerPlace (partnerSubgroup₂ al H) (be W) (β V) := by
  obtain ⟨β, hβ⟩ := exists_subtype_equiv_of_compatible_equiv (fun W : fullTowerPlace k L A l => W.1.comap (fixedLayer H).val.toRingHom)
    (fun W : fullTowerPlace k' L' A' l => W.1.comap (fixedLayer (partnerSubgroup₂ al H)).val.toRingHom) be
    (fun x => (∀ c : fullTowerLayerConstants (fixedLayer H), algebraMap (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) c ∈ x) ∧ x ≠ ⊤)
    (fun y => (∀ c : fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H)),
      algebraMap (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (fixedLayer (partnerSubgroup₂ al H)) c ∈ y) ∧ y ≠ ⊤)
    (fun x hx => by
      obtain ⟨W, hW⟩ := localUnitsAgree_up H ⟨x, hx⟩
      exact ⟨W, hW⟩)
    (fun y hy => by
      obtain ⟨W, hW⟩ := localUnitsAgree_up (partnerSubgroup₂ al H) ⟨y, hy⟩
      exact ⟨W, hW⟩)
    (fun W _ => localUnitsAgree_down hA2 (partnerSubgroup₂ al H) (be W))
    (fun W _ => localUnitsAgree_down hA1 H (be.symm W))
    (fun V W => placeRestrictionMatched_main al be hb H hH V W)
  exact ⟨β, fun W V hW => (hβ W V hW.symm).symm⟩

theorem localUnitsAgree_congr {al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l} {z : ℕ → k} {z' : ℕ → k'}
    {be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l} {H : Subgroup (fullTowerGaloisGroup k L A l)} {W W₀ : fullTowerPlace k L A l}
    {u : (ZMod l)ˣ} (h1 : W.1.comap (fixedLayer H).val.toRingHom = W₀.1.comap (fixedLayer H).val.toRingHom)
    (h2 : (be W).1.comap (fixedLayer (partnerSubgroup₂ al H)).val.toRingHom =
      (be W₀).1.comap (fixedLayer (partnerSubgroup₂ al H)).val.toRingHom)
    (h : OrderRelationUnitAt al z z' be H W u) : OrderRelationUnitAt al z z' be H W₀ u := by
  intro f f' hR V V' t t' m m' hV hV'
  exact h f f' hR V V' t t' m m' (h1.trans hV) (h2.trans hV')

end Two

theorem localUnitsAgree_of (hFd : LayersAreFunFields) : LocalUnitsAgree := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be hP hK hB H hH u hu W W₂
  classical
  obtain ⟨hp, hl, hlp, hs1, hs2, -, -⟩ := hP
  have hHo' := placeRestrictionMatched_partOpen al H hH
  obtain ⟨hac, hff⟩ := hFd p l k L A hp hl hlp hs1 H hH
  obtain ⟨hac', hff'⟩ := hFd p l k' L' A' hp hl hlp hs2 (partnerSubgroup₂ al H) hHo'
  have hpic := (hs1.2.2.2.2.2 H hH).1
  obtain ⟨β, hβ⟩ := localUnitsAgree_beta al be hs1.2.2.2.2.1 hs2.2.2.2.2.1 hB H hH
  let Wl : layerPlace H → fullTowerPlace k L A l := fun V => Classical.choose (localUnitsAgree_up H V)
  have hWl : ∀ V, liesOverLayerPlace H (Wl V) V := fun V => Classical.choose_spec (localUnitsAgree_up H V)
  have htot : ∀ f : fixedLayer H, f ≠ 0 → ∃ f' : fixedLayer (partnerSubgroup₂ al H), f' ≠ 0 ∧
      TowerKummerRelation al z z' H 1 (f : maximalProLExtension k L A l) (f' : maximalProLExtension k' L' A' l) := by
    intro f hf
    obtain ⟨f', hf'm, hKu⟩ := (hK.2.2 H hH 1).1 (f : maximalProLExtension k L A l) f.2
      (fun h => hf (Subtype.ext h))
    exact ⟨⟨f', hf'm⟩, fun h0 => hKu.2.1 (congrArg Subtype.val h0), hKu⟩
  haveI := hac
  haveI := hac'
  have hB1 := PadicSections.V.CBaseT_base (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) hff
  have hB2 := PadicSections.V.CBaseT_base (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (fixedLayer (partnerSubgroup₂ al H)) hff'
  have huniq : ∀ (W₀ : fullTowerPlace k L A l) (V : layerPlace H) (u₁ u₂ : (ZMod l)ˣ), liesOverLayerPlace H W₀ V →
      OrderRelationUnitAt al z z' be H W₀ u₁ → OrderRelationUnitAt al z z' be H W₀ u₂ → u₁ = u₂ := by
    intro W₀ V u₁ u₂ hV h1 h2
    obtain ⟨t, ht⟩ := hB1.2.1 V
    obtain ⟨f', hf', hR⟩ := htot t (localUnitsAgree_unifNe V t ht)
    obtain ⟨D', hD'⟩ := hB2.2.2.1 f' hf'
    obtain ⟨t', ht'⟩ := hB2.2.1 (β V)
    have e1 := h1 t f' hR V (β V) t t' 1 (D' (β V)) hV (hβ W₀ V hV) ht ht' (zpow_one _).symm
      (hD' (β V) t' ht')
    have e2 := h2 t f' hR V (β V) t t' 1 (D' (β V)) hV (hβ W₀ V hV) ht ht' (zpow_one _).symm
      (hD' (β V) t' ht')
    have e3 : (u₁ : ZMod l) = u₂ := by
      have := e1.symm.trans e2
      simpa using this
    exact Units.ext e3
  have hc := localUnitsAgree_holdsF (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H)))
    (fixedLayer (partnerSubgroup₂ al H)) l hl hpic hff hff' β
    (fun f f' => TowerKummerRelation al z z' H 1 (f : maximalProLExtension k L A l) (f' : maximalProLExtension k' L' A' l)) htot
    (fun V => u (Wl V)) (by
      intro f f' x m m' hR hm hm'
      obtain ⟨t, ht1, ht2, ht3⟩ := hm
      obtain ⟨t', ht1', ht2', ht3'⟩ := hm'
      exact hu (Wl x) f f' hR x (β x) t t' m m' (hWl x) (hβ _ x (hWl x)) ⟨ht1, ht2⟩
        ⟨ht1', ht2'⟩ ht3 ht3')
  have hres : ∀ W₀ : fullTowerPlace k L A l, ∃ V : layerPlace H, liesOverLayerPlace H W₀ V := fun W₀ =>
    ⟨⟨_, localUnitsAgree_down hs1.2.2.2.2.1 H W₀⟩, rfl⟩
  have hto : ∀ W₀ : fullTowerPlace k L A l, ∀ V : layerPlace H, liesOverLayerPlace H W₀ V → u W₀ = u (Wl V) := by
    intro W₀ V hV
    have h1 : W₀.1.comap (fixedLayer H).val.toRingHom = (Wl V).1.comap (fixedLayer H).val.toRingHom :=
      hV.trans (hWl V).symm
    have h2 := (placeRestrictionMatched_main al be hB H hH W₀ (Wl V)).1 h1
    exact huniq (Wl V) V _ _ (hWl V) (localUnitsAgree_congr h1 h2 (hu W₀)) (hu _)
  obtain ⟨V₁, hV₁⟩ := hres W
  obtain ⟨V₂, hV₂⟩ := hres W₂
  rw [hto W V₁ hV₁, hto W₂ V₂ hV₂]
  exact hc V₁ V₂

end G
end PadicSections

end
