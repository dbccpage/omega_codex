import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem valuation_const_eq_one₆ (V : B.HPlace K F) {c : K} (hc : c ≠ 0) :
    V.1.valuation (algebraMap K F c) = 1 := by
  have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  have h3 : V.1.valuation (algebraMap K F c) * V.1.valuation (algebraMap K F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = _ := h3.symm
    _ ≤ V.1.valuation (algebraMap K F c) := mul_le_of_le_one_right' h2

theorem const_unique_of_valuation_sub_lt_one₃ (V : B.HPlace K F) {z : F} {c c' : K}
    (h : V.1.valuation (z - algebraMap K F c) < 1) (h' : V.1.valuation (z - algebraMap K F c') < 1) :
    c = c' := by
  by_contra hne
  have hne' : c' - c ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have e1 := valuation_const_eq_one₆ V hne'
  have e : algebraMap K F (c' - c) = (z - algebraMap K F c) - (z - algebraMap K F c') := by
    rw [map_sub]; ring
  have e2 := lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt h h')
  rw [← e, e1] at e2
  exact lt_irrefl _ e2

theorem exists_const_congr_of_mem_place (V : B.HPlace K F) (hd : V.deg = 1) {z : F} (hz : z ∈ V.1) :
    ∃ c : K, V.1.valuation (z - algebraMap K F c) < 1 := by
  unfold B.HPlace.deg at hd
  have h1 : (Submodule.Quotient.mk (⟨1, V.1.one_mem⟩ : V.ring) :
      V.ring ⧸ (V.max).comap V.ring.subtype) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    intro h
    change V.1.valuation 1 < 1 at h
    simp at h
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 hd (Submodule.Quotient.mk ⟨z, hz⟩)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero] at hc
  change V.1.valuation (c • (1 : F) - z) < 1 at hc
  rwa [Algebra.smul_def, mul_one, ← Valuation.map_neg, neg_sub] at hc

end K
end PadicSections

end
