import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.ResidueValuationRing
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.ExtensionAssembly
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.KummerCover.ValuationRingExtension

noncomputable section

namespace PadicSections
namespace G

def ResiduePreimageValuationSubring {F' : Type} [Field F'] (W' : ValuationSubring F')
    (V : ValuationSubring (IsLocalRing.ResidueField W')) : ValuationSubring F' where
  toSubring := (V.toSubring.comap (IsLocalRing.residue W')).map W'.subtype
  mem_or_inv_mem' := by
    intro x
    by_cases hx : x ∈ W'
    · by_cases hr : IsLocalRing.residue W' ⟨x, hx⟩ = 0
      · left
        refine Subring.mem_map.2 ⟨⟨x, hx⟩, ?_, rfl⟩
        show IsLocalRing.residue W' ⟨x, hx⟩ ∈ V
        rw [hr]; exact V.zero_mem
      rcases V.mem_or_inv_mem (IsLocalRing.residue W' ⟨x, hx⟩) with h | h
      · left; exact Subring.mem_map.2 ⟨⟨x, hx⟩, h, rfl⟩
      · right
        refine Subring.mem_map.2 ⟨⟨x⁻¹, inv_mem_of_residue_ne_zero W' ⟨x, hx⟩ hr⟩, ?_, rfl⟩
        show IsLocalRing.residue W' _ ∈ V
        rw [residue_inv_of_residue_ne_zero W' ⟨x, hx⟩ hr]
        exact h
    · right
      have hi : x⁻¹ ∈ W' := (W'.mem_or_inv_mem x).resolve_left hx
      refine Subring.mem_map.2 ⟨⟨x⁻¹, hi⟩, ?_, rfl⟩
      show IsLocalRing.residue W' ⟨x⁻¹, hi⟩ ∈ V
      have h0 : IsLocalRing.residue W' ⟨x⁻¹, hi⟩ = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
          valuation_lt_one_iff_mem_and_inv_not_mem₃]
        right
        exact ⟨hi, by rw [inv_inv]; exact hx⟩
      rw [h0]; exact V.zero_mem

theorem mem_residuePreimageValuationSubring_iff {F' : Type} [Field F'] (W' : ValuationSubring F')
    (V : ValuationSubring (IsLocalRing.ResidueField W')) (x : F') :
    x ∈ ResiduePreimageValuationSubring W' V ↔ ∃ h : x ∈ W', IsLocalRing.residue W' ⟨x, h⟩ ∈ V := by
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := Subring.mem_map.1 hx
    exact ⟨a.2, ha⟩
  · rintro ⟨h, hr⟩
    exact Subring.mem_map.2 ⟨⟨x, h⟩, hr, rfl⟩

theorem subringExtendsInsideExtension_holds : SubringExtendsInsideExtension := by
  intro F F' _ _ _ u W W' hle hW'
  have hB : ∀ a : F, algebraMap F F' a ∈ W' ↔ a ∈ W := fun a => by rw [← hW']; rfl
  obtain ⟨ι, hι⟩ := PadicSections.Z.exists_residueField_map W (IsLocalRing.residue W) IsLocalRing.residue_surjective
    (fun a => by rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]) W' hB
  letI : Algebra (IsLocalRing.ResidueField W) (IsLocalRing.ResidueField W') := ι.toAlgebra
  obtain ⟨V, hV⟩ := PadicSections.Z.exists_valuationSubring_lying_over (F := IsLocalRing.ResidueField W)
    (F' := IsLocalRing.ResidueField W') (ResidueImageValuationSubring u W)
  have hV' : ∀ y, ι y ∈ V ↔ y ∈ ResidueImageValuationSubring u W := hV
  refine ⟨ResiduePreimageValuationSubring W' V, fun x hx => ((mem_residuePreimageValuationSubring_iff W' V x).1 hx).1, ?_⟩
  ext a
  rw [ValuationSubring.mem_comap, mem_residuePreimageValuationSubring_iff]
  constructor
  · rintro ⟨h, hr⟩
    have ha : a ∈ W := (hB a).1 h
    rw [← hι a ha h] at hr
    exact (residue_mem_residueImageValuationSubring_iff u W hle ⟨a, ha⟩).1 ((hV' _).1 hr)
  · intro ha
    have haW := hle ha
    have h := (hB a).2 haW
    refine ⟨h, ?_⟩
    rw [← hι a haW h]
    exact (hV' _).2 ((residue_mem_residueImageValuationSubring_iff u W hle ⟨a, haW⟩).2 ha)

end G
end PadicSections
