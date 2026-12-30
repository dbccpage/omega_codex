import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels

theorem exists_pow_eq_self_of_isIntegral {l : ℕ} [Fact l.Prime] {κ : Type} [Field κ] [CharP κ l] (c : κ) (hc : IsIntegral ℤ c) :
    ∃ N : ℕ, 2 ≤ N ∧ c ^ N = c := by
  let _i : Algebra (ZMod l) κ := ZMod.algebra κ l
  have hc' : IsIntegral (ZMod l) c := hc.tower_top
  let F := IntermediateField.adjoin (ZMod l) ({c} : Set κ)
  have _h : FiniteDimensional (ZMod l) F := IntermediateField.adjoin.finiteDimensional hc'
  have _h : Finite F := Module.finite_of_finite (ZMod l)
  let _i : Fintype F := Fintype.ofFinite F
  have hmem : c ∈ F := IntermediateField.mem_adjoin_simple_self _ _
  have h := FiniteField.pow_card (⟨c, hmem⟩ : F)
  refine ⟨Fintype.card F, ?_, ?_⟩
  · have : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  · exact congrArg Subtype.val h

theorem norm_eq_one_of_pow_eq_self {S : Type} [NormedField S] (z : S) (hz : z ≠ 0) (N : ℕ) (hN : 2 ≤ N) (h : z ^ N = z) :
    ‖z‖ = 1 := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have e : N = (N - 1) + 1 := by omega
  have h1 : ‖z‖ ^ (N - 1) * ‖z‖ = 1 * ‖z‖ := by rw [← pow_succ, ← e, ← norm_pow, h, one_mul]
  have h2 : ‖z‖ ^ (N - 1) = 1 := mul_right_cancel₀ hpos.ne' h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h2

section U
variable {S : Type} [NormedField S] [IsUltrametricDist S]

theorem norm_add_eq_left_of_norm_lt₃ (a r : S) (h : ‖r‖ < ‖a‖) : ‖a + r‖ = ‖a‖ := by
  apply le_antisymm
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl h.le)
  · have e : a = (a + r) - r := by ring
    have h1 : ‖a‖ ≤ max ‖a + r‖ ‖r‖ := by
      calc ‖a‖ = ‖(a + r) + (-r)‖ := by rw [← sub_eq_add_neg, ← e]
        _ ≤ max ‖a + r‖ ‖-r‖ := IsUltrametricDist.norm_add_le_max _ _
        _ = max ‖a + r‖ ‖r‖ := by rw [norm_neg]
    rcases le_max_iff.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.2 h)

theorem norm_sum_lt_of_forall_norm_lt {ι : Type} (s : Finset ι) (a : ι → S) {c : ℝ} (hc : 0 < c) (h : ∀ i ∈ s, ‖a i‖ < c) :
    ‖∑ i ∈ s, a i‖ < c := by
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

end U
end PadicSections.G.LocalCurveModels
