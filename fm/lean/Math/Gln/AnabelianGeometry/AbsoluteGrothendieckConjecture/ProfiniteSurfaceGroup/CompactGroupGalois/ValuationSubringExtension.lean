import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.ArtinTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
open Polynomial
noncomputable section

variable {M KK : Type} [Field M] [Field KK] [Algebra M KK]

theorem exists_valuationSubring_comap_algebraMap_eq₄ (V : ValuationSubring M) : ∃ O : ValuationSubring KK, O.comap (algebraMap M KK) = V := by
  let A : LocalSubring KK := LocalSubring.map (algebraMap M KK) V.toLocalSubring
  obtain ⟨B, hle, hloc⟩ := A.exists_le_valuationSubring
  refine ⟨B, ValuationSubring.ext _ _ fun w => ⟨fun hw => ?_, fun hw => hle (Subring.mem_map.2 ⟨w, hw, rfl⟩)⟩⟩
  rw [ValuationSubring.mem_comap] at hw
  by_contra hwV
  have hw0 : w ≠ 0 := fun h => hwV (h ▸ V.zero_mem)
  have hi : w⁻¹ ∈ V := (V.mem_or_inv_mem w).resolve_left hwV
  let a : A.toSubring := ⟨algebraMap M KK w⁻¹, Subring.mem_map.2 ⟨w⁻¹, hi, rfl⟩⟩
  have hu : IsUnit (Subring.inclusion hle a) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap M KK w, hw⟩, Subtype.ext ?_⟩
    change algebraMap M KK w⁻¹ * algebraMap M KK w = 1
    rw [← map_mul, inv_mul_cancel₀ hw0, map_one]
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 (IsLocalHom.map_nonunit a hu)
  obtain ⟨v, hv, hvb⟩ := Subring.mem_map.1 b.2
  have h1 : algebraMap M KK (w⁻¹ * v) = 1 := by
    rw [map_mul, hvb]; exact congrArg Subtype.val hb
  have h2 : w⁻¹ * v = 1 := (algebraMap M KK).injective (by rw [h1, map_one])
  rw [inv_mul_eq_one₀ hw0] at h2
  exact hwV (h2 ▸ hv)

theorem valuationSubring_comap_ne_top_of_isAlgebraic₂ [Algebra.IsAlgebraic M KK] {O : ValuationSubring KK} (hO : O ≠ ⊤) :
    O.comap (algebraMap M KK) ≠ ⊤ := by
  intro htop
  apply hO
  rw [eq_top_iff]
  intro z _
  have hall : ∀ c : M, algebraMap M KK c ∈ O := fun c => by
    have : c ∈ O.comap (algebraMap M KK) := by rw [htop]; exact ValuationSubring.mem_top _
    exact this
  obtain ⟨P, hPm, hPz⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := M) z).isIntegral
  have hl : P.map (algebraMap M KK) ∈ lifts (O.subtype) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact ⟨⟨_, hall _⟩, rfl⟩
  obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_degree_eq_and_monic hl (hPm.map _)
  have hint : IsIntegral O z := by
    refine ⟨Q, hQm, ?_⟩
    rw [eval₂_eq_eval_map]
    have e : Q.map (algebraMap O KK) = P.map (algebraMap M KK) := hQ
    rw [e, ← eval₂_eq_eval_map]
    exact hPz
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
