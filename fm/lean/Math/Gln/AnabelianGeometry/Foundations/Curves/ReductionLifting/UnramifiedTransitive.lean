import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.PlaceBelow

noncomputable section
namespace PadicSections
namespace G
open Polynomial PadicSections.B PadicSections.V

theorem exists_place_comap_eq₅ {K F F' : Type} [Field K] [Field F] [Field F'] [Algebra K F]
    [Algebra K F'] [Algebra F F'] [IsScalarTower K F F'] (Q : HPlace K F) :
    ∃ P : HPlace K F', P.1.comap (algebraMap F F') = Q.1 := by
  obtain ⟨V, hV⟩ := (LocalSubring.map (algebraMap F F') Q.1.toLocalSubring).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := hV
  have himg : ∀ x ∈ Q.1, algebraMap F F' x ∈ V := fun x hx =>
    hle ⟨x, hx, rfl⟩
  have hcomap : V.comap (algebraMap F F') = Q.1 := by
    ext x
    rw [ValuationSubring.mem_comap]
    refine ⟨fun hx => ?_, himg x⟩
    by_contra hxQ
    have hx0 : x ≠ 0 := fun h => hxQ (h ▸ Q.1.zero_mem)
    have hinv : x⁻¹ ∈ Q.1 := (Q.1.mem_or_inv_mem x).resolve_left hxQ
    let y : (LocalSubring.map (algebraMap F F') Q.1.toLocalSubring).toSubring :=
      ⟨algebraMap F F' x⁻¹, ⟨x⁻¹, hinv, rfl⟩⟩
    have hu : IsUnit (Subring.inclusion hle y) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap F F' x, hx⟩, Subtype.ext ?_⟩
      change algebraMap F F' x⁻¹ * algebraMap F F' x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    have hu' : IsUnit y := hloc.map_nonunit y hu
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.1 hu'
    obtain ⟨w, hw, hwz⟩ := z.2
    have : algebraMap F F' x⁻¹ * algebraMap F F' w = 1 := by
      have := congrArg Subtype.val hz
      simp only [Subring.coe_mul, Subring.coe_one] at this
      rw [hwz]; exact this
    rw [← map_mul, ← map_one (algebraMap F F')] at this
    have h2 := (algebraMap F F').injective this
    have : w = x := by
      field_simp at h2; exact h2
    exact hxQ (this ▸ hw)
  refine ⟨⟨V, fun c => ?_, fun h => Q.2.2 ?_⟩, hcomap⟩
  · rw [IsScalarTower.algebraMap_apply K F F']; exact himg _ (Q.2.1 c)
  · rw [← hcomap, h]; rfl

theorem placesOverSet_placesOverSet {K F F'' F' : Type} [Field K] [Field F] [Field F''] [Field F']
    [Algebra K F] [Algebra K F''] [Algebra K F'] [Algebra F F''] [Algebra F'' F'] [Algebra F F']
    [IsScalarTower K F F''] [IsScalarTower F F'' F'] [Algebra.IsAlgebraic F'' F']
    [IsScalarTower K F'' F']
    (S : Set (HPlace K F)) :
    PlacesOverSet (F := F'') (F' := F') (PlacesOverSet (F := F) (F' := F'') S) = PlacesOverSet (F := F) (F' := F') S := by
  ext P
  simp only [PlacesOverSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Q, ⟨P0, hP0, hQ⟩, hPQ⟩
    refine ⟨P0, hP0, ?_⟩
    rw [IsScalarTower.algebraMap_eq F F'' F', ← ValuationSubring.comap_comap, hPQ, hQ]
  · rintro ⟨P0, hP0, hP⟩
    refine ⟨PlaceBelowAlgebraic (F := F'') P, ⟨P0, hP0, ?_⟩, rfl⟩
    rw [placeBelowAlgebraic_val, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq, hP]


theorem isUnramifiedOffPlaces_of_tower_top {k Fb K Fb' : Type} [Field k] [Field Fb] [Field K] [Field Fb']
    [Algebra k Fb] [Algebra k K] [Algebra k Fb'] [Algebra Fb K] [Algebra K Fb'] [Algebra Fb Fb']
    [IsScalarTower k Fb K] [IsScalarTower Fb K Fb'] [IsScalarTower k K Fb']
    (S : Set (HPlace k Fb)) (h : IsUnramifiedOffPlaces S Fb') : IsUnramifiedOffPlaces S K := by
  intro W V hV hWV t ht
  obtain ⟨W', hW'⟩ := exists_place_comap_eq₅ (F' := Fb') W
  have hV' : V.1 = W'.1.comap (algebraMap Fb Fb') := by
    rw [hWV, ← hW', ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have h1 := h W' V hV hV' t ht
  refine unif_down W' W hW'.symm _ ?_
  rw [← IsScalarTower.algebraMap_apply]; exact h1

theorem unr_trans {K F F'' F' : Type} [Field K] [Field F] [Field F''] [Field F']
    [Algebra K F] [Algebra K F''] [Algebra K F'] [Algebra F F''] [Algebra F'' F'] [Algebra F F']
    [IsScalarTower K F F''] [IsScalarTower F F'' F'] [Algebra.IsAlgebraic F'' F']
    [IsScalarTower K F'' F'] (S : Set (HPlace K F))
    (h1 : IsUnramifiedOffPlaces S F'') (h2 : IsUnramifiedOffPlaces (PlacesOverSet (F := F) (F' := F'') S) F') :
    IsUnramifiedOffPlaces S F' := by
  intro W V hV hWV t ht
  let W'' : HPlace K F'' := PlaceBelowAlgebraic (F := F'') W
  have hV'' : V.1 = W''.1.comap (algebraMap F F'') := by
    rw [hWV, placeBelowAlgebraic_val, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have hu := h1 W'' V hV hV'' t ht
  have hW'' : W'' ∉ PlacesOverSet (F := F) (F' := F'') S := by
    rintro ⟨P, hP, hPW⟩
    apply hV
    have : P = V := Subtype.ext (by rw [← hPW, hV''])
    exact this ▸ hP
  have := h2 W W'' hW'' rfl _ hu
  rw [← IsScalarTower.algebraMap_apply] at this
  exact this

end G
end PadicSections
