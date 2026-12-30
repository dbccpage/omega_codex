import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.Statements

noncomputable section

namespace PadicSections
namespace K
namespace PlaceExtensionExistence

theorem ext_exists {F K : Type} [Field F] [Field K] [Algebra F K] (V : ValuationSubring F) :
    ∃ W : ValuationSubring K, ∀ a : F, algebraMap F K a ∈ W ↔ a ∈ V := by
  obtain ⟨A, h, hl⟩ := IsLocalRing.exists_factor_valuationRing ((algebraMap F K).comp V.subtype)
  refine ⟨A, fun a => ⟨fun ha => ?_, fun ha => h ⟨a, ha⟩⟩⟩
  by_contra hav
  have ha0 : a ≠ 0 := by rintro rfl; exact hav V.zero_mem
  have hinv : a⁻¹ ∈ V := (V.mem_or_inv_mem a).resolve_left hav
  have hu : IsUnit (((algebraMap F K).comp V.subtype).codRestrict A.toSubring h ⟨a⁻¹, hinv⟩) :=
    isUnit_iff_exists_inv.mpr ⟨⟨algebraMap F K a, ha⟩, Subtype.ext (by simp [ha0])⟩
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp (hl.map_nonunit _ hu)
  have hb' : (b : F) = a := by
    have := congrArg Subtype.val hb
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
    field_simp at this
    exact this
  exact hav (hb' ▸ b.2)

end PlaceExtensionExistence

theorem existsPlaceAbove_holds : ExistsPlaceAbove := by
  intro p g Om F E _ _ _ _ _ f C _ V
  obtain ⟨W, hW⟩ := PlaceExtensionExistence.ext_exists (K := S3M Om F E p) V.1
  exact ⟨W, hW⟩

end K
end PadicSections

end
