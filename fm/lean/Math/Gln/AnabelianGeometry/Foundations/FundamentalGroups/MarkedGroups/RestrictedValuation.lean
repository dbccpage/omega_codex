import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.CanonicalGenerator

noncomputable section

namespace PadicSections
namespace G

open B

namespace CanonicalGeneratorRestriction

theorem val_eq_one_iff {K : Type} [Field K] (B : ValuationSubring K) {u : K} (hu : u ≠ 0) :
    B.valuation u = 1 ↔ u ∈ B ∧ u⁻¹ ∈ B := by
  rw [← B.valuation_le_one_iff, ← B.valuation_le_one_iff, map_inv₀]
  have hp : 0 < B.valuation u := by
    rw [zero_lt_iff]; exact (B.valuation.ne_zero_iff).2 hu
  constructor
  · intro h; rw [h, inv_one]; exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨h1, h2⟩; exact le_antisymm h1 ((inv_le_one₀ hp).1 h2)

theorem val_lt_one_iff {K : Type} [Field K] (B : ValuationSubring K) {u : K} (hu : u ≠ 0) :
    B.valuation u < 1 ↔ u ∈ B ∧ u⁻¹ ∉ B := by
  rw [lt_iff_le_and_ne, B.valuation_le_one_iff, Ne, val_eq_one_iff B hu]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ⟨h1, h⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 h.2⟩

section
variable {L A : Type} [Field L] [Field A] [Algebra L A] {E E' : IntermediateField L A}

theorem comap_ne_top (h : E ≤ E') [IsGalois L E'] (W' : ValuationSubring E') (hW' : W' ≠ ⊤) :
    W'.comap (IntermediateField.inclusion h).toRingHom ≠ ⊤ := by
  intro h1
  apply valuationSubring_comap_ne_top₂ (L := L) (T := E') W' hW'
  refine eq_top_iff.2 fun a _ => ?_
  have : algebraMap L E a ∈ W'.comap (IntermediateField.inclusion h).toRingHom :=
    h1 ▸ ValuationSubring.mem_top _
  rw [ValuationSubring.mem_comap] at this
  exact ValuationSubring.mem_comap.2 (by simpa using this)

theorem incl_alg (h : E ≤ E') (a : L) :
    (IntermediateField.inclusion h).toRingHom (algebraMap L E a) = algebraMap L E' a := by
  simp

theorem comap_comap_L (h : E ≤ E') (W' : ValuationSubring E') :
    (W'.comap (IntermediateField.inclusion h).toRingHom).comap (algebraMap L E) =
      W'.comap (algebraMap L E') := by
  ext a; rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, incl_alg,
    ValuationSubring.mem_comap]

theorem val_one (h : E ≤ E') (W' : ValuationSubring E') {u : E} (hu : u ≠ 0) :
    (W'.comap (IntermediateField.inclusion h).toRingHom).valuation u = 1 ↔
      W'.valuation ((IntermediateField.inclusion h).toRingHom u) = 1 := by
  have hu' : (IntermediateField.inclusion h).toRingHom u ≠ 0 := (map_ne_zero _).2 hu
  rw [val_eq_one_iff _ hu, val_eq_one_iff _ hu', ValuationSubring.mem_comap,
    ValuationSubring.mem_comap, map_inv₀]

theorem val_lt (h : E ≤ E') (W' : ValuationSubring E') {u : E} (hu : u ≠ 0) :
    (W'.comap (IntermediateField.inclusion h).toRingHom).valuation u < 1 ↔
      W'.valuation ((IntermediateField.inclusion h).toRingHom u) < 1 := by
  have hu' : (IntermediateField.inclusion h).toRingHom u ≠ 0 := (map_ne_zero _).2 hu
  rw [val_lt_one_iff _ hu, val_lt_one_iff _ hu', ValuationSubring.mem_comap,
    ValuationSubring.mem_comap, map_inv₀]

end

end CanonicalGeneratorRestriction

end G
end PadicSections

end
