import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.MackeyFormula.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.IntegralComap

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace ValuationRingFiniteMembership

theorem mem_of_pow {F : Type} [Field F] (V : ValuationSubring F) (z : F) (n : ℕ)
    (hz : z ^ (n + 2) = z) : z ∈ V := by
  by_cases h0 : z = 0
  · rw [h0]; exact V.zero_mem
  rcases V.mem_or_inv_mem z with h | h
  · exact h
  · have h1 : z ^ (n + 1) = 1 := by
      have : z * z ^ (n + 1) = z * 1 := by rw [mul_one, ← pow_succ']; exact hz
      exact mul_left_cancel₀ h0 this
    have : z = (z⁻¹) ^ n := by
      rw [inv_pow]
      have h2 : z ^ n * z = 1 := by rw [← pow_succ]; exact h1
      exact eq_inv_of_mul_eq_one_right h2
    rw [this]; exact V.pow_mem h n

theorem fin_mem {ka F : Type} [Field ka] [Finite ka] [Field F] (f : ka →+* F)
    (V : ValuationSubring F) (c : ka) : f c ∈ V := by
  have : Fintype ka := Fintype.ofFinite ka
  have hq : 2 ≤ Fintype.card ka := Fintype.one_lt_card
  apply mem_of_pow V _ (Fintype.card ka - 2)
  rw [← map_pow, Nat.sub_add_cancel hq, FiniteField.pow_card]

end ValuationRingFiniteMembership

namespace FunctionFieldLFunctionRoots

theorem existsPlaceBelow_holds : ExistsPlaceBelow := by
  intro l p _ _ _ ka K _ _ _ _ _ _ N _ _ _ _ _ C _ η ka' _ _ r _ _ j y
  refine ⟨⟨y.1.comap (algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))), fun c => ?_, ?_⟩, rfl⟩
  · show algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) (algebraMap ka K c) ∈ y.1
    exact ValuationRingFiniteMembership.fin_mem ((algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))).comp (algebraMap ka K)) y.1 c
  · refine ptUpInt_ne_top (L := K) (algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) (fun c => rfl) (fun z => ?_) y.1 y.2.2
    exact (IntermediateField.isIntegral_iff).2 (Algebra.IsIntegral.isIntegral (z : HE.Cl K))

end FunctionFieldLFunctionRoots
end G
end PadicSections
