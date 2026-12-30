import Mathlib

namespace PadicSections
namespace G

theorem ptAvgVal_ext {F E : Type} [Field F] [Field E] [Algebra F E] (V : ValuationSubring F) :
    ∃ W : ValuationSubring E, W.comap (algebraMap F E) = V := by
  let A : LocalSubring E := V.toLocalSubring.map (algebraMap F E)
  obtain ⟨W, hle, hloc⟩ := A.exists_le_valuationSubring
  refine ⟨W, ?_⟩
  ext x
  rw [ValuationSubring.mem_comap]
  constructor
  · intro hx
    by_contra hxV
    have hx0 : x ≠ 0 := by rintro rfl; exact hxV V.zero_mem
    have hinv : x⁻¹ ∈ V := (V.mem_or_inv_mem x).resolve_left hxV
    have hyA : algebraMap F E x⁻¹ ∈ A.toSubring := Subring.mem_map.mpr ⟨x⁻¹, hinv, rfl⟩
    have hu : IsUnit (Subring.inclusion hle ⟨_, hyA⟩) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap F E x, hx⟩, Subtype.ext ?_⟩
      show algebraMap F E x⁻¹ * algebraMap F E x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit _ hu)
    have hz1 : algebraMap F E x⁻¹ * (z : E) = 1 := congrArg Subtype.val hz
    have hz' : (z : E) = algebraMap F E x := by
      have hne : algebraMap F E x⁻¹ ≠ 0 := by
        rw [map_inv₀]; exact inv_ne_zero ((map_ne_zero _).mpr hx0)
      have h2 : algebraMap F E x⁻¹ * algebraMap F E x = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
      exact mul_left_cancel₀ hne (hz1.trans h2.symm)
    obtain ⟨x', hx', hxx⟩ := Subring.mem_map.mp (show (z : E) ∈ A.toSubring from z.2)
    rw [hz'] at hxx
    exact hxV ((algebraMap F E).injective hxx ▸ hx')
  · intro hx
    exact hle (Subring.mem_map.mpr ⟨x, hx, rfl⟩)

theorem ptAvgVal_top {F E : Type} [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
    (W : ValuationSubring E) (h : W.comap (algebraMap F E) = ⊤) : W = ⊤ := by
  ext x
  simp only [ValuationSubring.mem_top, iff_true]
  have hF : ∀ a : F, algebraMap F E a ∈ W := fun a => by
    have : a ∈ W.comap (algebraMap F E) := h ▸ ValuationSubring.mem_top a
    exact this
  obtain ⟨p, hpm, hp⟩ := (Algebra.IsIntegral.isIntegral (R := F) x)
  have hl : p.map (algebraMap F E) ∈ Polynomial.lifts W.toSubring.subtype := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, hF _⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hpm.map _)
  have hi : IsIntegral W.toLocalSubring.toSubring x := by
    refine ⟨q, hqm, ?_⟩
    have : (q.map W.toSubring.subtype).eval x = 0 := by
      rw [hq, Polynomial.eval_map]; exact hp
    rw [Polynomial.eval_map] at this
    exact this
  exact LocalSubring.mem_of_isMax_of_isIntegral W.isMax_toLocalSubring hi

end G
end PadicSections
