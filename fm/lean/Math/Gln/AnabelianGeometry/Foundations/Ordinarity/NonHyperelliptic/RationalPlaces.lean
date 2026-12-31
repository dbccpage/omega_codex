import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.NestedValuationRings
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.RationalValues

universe u

namespace PadicSections
namespace O
open PadicSections.B Polynomial

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem exists_place_valuation_lt_one₂ {z : F} (hz : Transcendental k z) :
    ∃ V : HPlace k F, V.1.valuation z < 1 := by
  classical
  let A : Subring F := (Algebra.adjoin k {z}).toSubring
  let z' : A := ⟨z, Algebra.subset_adjoin (Set.mem_singleton z)⟩
  have hI : Ideal.span {z'} ≠ ⊤ := by
    intro h
    rw [Ideal.span_singleton_eq_top] at h
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 h
    have hw' : z * (w : F) = 1 := congrArg Subtype.val hw
    have hwm : (w : F) ∈ Algebra.adjoin k {z} := w.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hwm
    obtain ⟨p, hp⟩ := hwm
    apply hz
    refine ⟨X * p - 1, fun h0 => ?_, ?_⟩
    · have := congrArg (fun q : k[X] => q.coeff 0) h0
      simp at this
    · have hp' : aeval z p = (w : F) := hp
      simp [hp', hw']
  obtain ⟨B, hAB, hBn⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hzB : z ∈ B.nonunits := hBn ⟨z', Ideal.subset_span rfl, rfl⟩
  have hzv : B.valuation z < 1 := (B.mem_nonunits_iff).1 hzB
  have hz0 : z ≠ 0 := by
    rintro rfl; exact hz (isAlgebraic_zero)
  refine ⟨⟨B, fun c => hAB ((Algebra.adjoin k {z}).algebraMap_mem c), fun htop => ?_⟩, hzv⟩
  rw [valuation_lt_one_iff_inv_not_mem₁₁ _ hz0, htop] at hzv
  exact hzv (ValuationSubring.mem_top _)

theorem aeval_div_aeval_mem_iff_natTrailingDegree {z : F} (hz0 : z ≠ 0) (U : HPlace k F) (hU : U.1.valuation z < 1)
    (r s : k[X]) : aeval z r / aeval z s ∈ U.1 ↔
      (r = 0 ∨ s = 0 ∨ s.natTrailingDegree ≤ r.natTrailingDegree) := by
  by_cases hr : r = 0
  · subst hr; simp [U.1.zero_mem]
  by_cases hs : s = 0
  · subst hs; simp [U.1.zero_mem]
  simp only [hr, hs, false_or]
  have hv0 : 0 < U.1.valuation z := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz0)
  rw [← U.1.valuation_le_one_iff, map_div₀, PadicSections.Y.valuation_aeval_eq_pow_natTrailingDegree₄ U hz0 hU hr,
    PadicSections.Y.valuation_aeval_eq_pow_natTrailingDegree₄ U hz0 hU hs, div_le_one₀ (pow_pos hv0 _)]
  exact pow_le_pow_iff_right_of_lt_one₀ hv0 hU

theorem mem_iff_mem_of_mem_adjoin_of_zeros {z : F} (hz0 : z ≠ 0) {V W : HPlace k F} (hV : V.1.valuation z < 1)
    (hW : W.1.valuation z < 1) : ∀ y ∈ IntermediateField.adjoin k {z}, y ∈ V.1 ↔ y ∈ W.1 := by
  intro y hy
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k y).1 hy
  rw [aeval_div_aeval_mem_iff_natTrailingDegree hz0 V hV, aeval_div_aeval_mem_iff_natTrailingDegree hz0 W hW]

end O
end PadicSections
