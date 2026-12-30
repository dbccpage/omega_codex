import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.RationalFunctionNormalization
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingChart.ResidueOfIntegral
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace ApproximationNormBounds
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem exists_valuation_sub_one_lt_and_lt (h0 : M0) (M : GaussModel b F) (i : Fin M.n) (y : Fin M.n → F) (hy : ∀ j, y j ≠ 0) :
    ∃ s : F, (∀ j, s ∈ M.V j) ∧ (M.V i).valuation (s - 1) < 1 ∧
      ∀ j, j ≠ i → (M.V j).valuation s < (M.V j).valuation (y j) := by
  obtain ⟨s, hsV, hs1, hs0⟩ := exists_approximate_idempotent M ((h0 l Ω F).2 κ b).1 i
  have hN : ∀ j, ∃ N : ℕ, j ≠ i → (M.V j).valuation s ^ N < (M.V j).valuation (y j) := by
    intro j
    by_cases hj : j = i
    · exact ⟨0, fun h => absurd hj h⟩
    · obtain ⟨N, hN⟩ := exists_valuation_pow_lt_archimedean M j (hy j) (hs0 j hj)
      exact ⟨N, fun _ => hN⟩
  choose N hN using hN
  refine ⟨s ^ (∑ j, N j), fun j => pow_mem (hsV j) _, ?_, fun j hj => ?_⟩
  · have := ComponentReductionValues.valuation_pow_sub_pow_lt_one₅ (M.V i) (hsV i) (one_mem _) hs1 (∑ j, N j)
    simpa [one_pow] using this
  · rw [map_pow]
    refine lt_of_le_of_lt ?_ (hN j hj)
    exact pow_le_pow_right_of_le_one' (((M.V j).valuation_le_one_iff _).2 (hsV j))
      (Finset.single_le_sum (fun k _ => Nat.zero_le (N k)) (Finset.mem_univ j))

theorem exists_valuation_mul_sub_one_lt_one (h0 : M0) (M : GaussModel b F) (cc : Fin M.n → Ω) (hc : ∀ i, cc i ≠ 0) :
    ∃ β : F, ∀ i, (M.V i).valuation (algebraMap Ω F (cc i) * β - 1) < 1 := by
  have hs : ∀ i, ∃ s : F, (∀ j, s ∈ M.V j) ∧ (M.V i).valuation (s - 1) < 1 ∧
      ∀ j, j ≠ i → (M.V j).valuation s < (M.V j).valuation (algebraMap Ω F (cc i / cc j)) := fun i =>
    exists_valuation_sub_one_lt_and_lt h0 M i (fun j => algebraMap Ω F (cc i / cc j))
      (fun j => (_root_.map_ne_zero _).2 (div_ne_zero (hc i) (hc j)))
  choose s hsV hs1 hs0 using hs
  refine ⟨∑ i, algebraMap Ω F (cc i)⁻¹ * s i, fun j => ?_⟩
  have hsplit : algebraMap Ω F (cc j) * ∑ i, algebraMap Ω F (cc i)⁻¹ * s i - 1 =
      (s j - 1) + ∑ i ∈ Finset.univ.erase j, algebraMap Ω F (cc j / cc i) * s i := by
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have e1 : algebraMap Ω F (cc j) * (algebraMap Ω F (cc j)⁻¹ * s j) = s j := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hc j), map_one, one_mul]
    rw [e1]
    have e2 : ∀ i ∈ Finset.univ.erase j, algebraMap Ω F (cc j) * (algebraMap Ω F (cc i)⁻¹ * s i) =
        algebraMap Ω F (cc j / cc i) * s i := by
      intro i _; rw [← mul_assoc, ← map_mul, div_eq_mul_inv]
    rw [Finset.sum_congr rfl e2]; ring
  rw [hsplit]
  refine Valuation.map_add_lt _ (hs1 j) (Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_)
  have hij : j ≠ i := (Finset.ne_of_mem_erase hi).symm
  have ha : (M.V j).valuation (algebraMap Ω F (cc j / cc i)) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 (div_ne_zero (hc j) (hc i))
  have hlt := hs0 i j hij
  rw [map_mul]
  calc (M.V j).valuation (algebraMap Ω F (cc j / cc i)) * (M.V j).valuation (s i)
      < (M.V j).valuation (algebraMap Ω F (cc j / cc i)) * (M.V j).valuation (algebraMap Ω F (cc i / cc j)) :=
        mul_lt_mul_of_pos_left hlt (zero_lt_iff.2 ha)
    _ = 1 := by
        rw [← map_mul, ← map_mul, div_mul_div_comm, mul_comm (cc i), div_self (mul_ne_zero (hc j) (hc i)),
          map_one, map_one]

end ApproximationNormBounds
end PadicSections.G.LocalCurveModels
