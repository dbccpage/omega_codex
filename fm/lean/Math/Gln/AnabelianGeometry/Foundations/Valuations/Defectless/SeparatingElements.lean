import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.Incomparability
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem exists_separating_two_gaussPlaces {i j : Fin M.n} (hij : i ≠ j) :
    ∃ x : F, 1 < (M.V i).valuation x ∧ (M.V j).valuation x < 1 := by
  have h1 : ¬ ∀ x ∈ M.V i, x ∈ M.V j := fun h => hij (gaussPlace_eq_of_subset M h)
  have h2 : ¬ ∀ x ∈ M.V j, x ∈ M.V i := fun h => hij (gaussPlace_eq_of_subset M h).symm
  push Not at h1 h2
  obtain ⟨a, hai, haj⟩ := h1
  obtain ⟨c, hcj, hci⟩ := h2
  have ha0 : a ≠ 0 := by rintro rfl; exact haj (M.V j).zero_mem
  have hva : 0 < (M.V i).valuation a := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha0)
  have gti : 1 < (M.V i).valuation c :=
    lt_of_not_ge (fun h => hci (((M.V i).valuation_le_one_iff _).1 h))
  have gtj : 1 < (M.V j).valuation a :=
    lt_of_not_ge (fun h => haj (((M.V j).valuation_le_one_iff _).1 h))
  refine ⟨c / a, ?_, ?_⟩
  · rw [map_div₀, lt_div_iff₀ hva, one_mul]
    exact lt_of_le_of_lt (((M.V i).valuation_le_one_iff _).2 hai) gti
  · rw [map_div₀, div_lt_one₀ (lt_trans zero_lt_one gtj)]
    exact lt_of_le_of_lt (((M.V j).valuation_le_one_iff _).2 hcj) gtj

theorem exists_uniform_valuation_pow_mul_lt_one (S : Finset (Fin M.n)) {x z : F} (hz : z ≠ 0)
    (hx : ∀ j ∈ S, (M.V j).valuation x < 1) :
    ∃ N : ℕ, ∀ j ∈ S, ∀ N', N ≤ N' → (M.V j).valuation x ^ N' * (M.V j).valuation z < 1 := by
  have hN : ∀ j ∈ S, ∃ N : ℕ, (M.V j).valuation x ^ N < (M.V j).valuation z⁻¹ :=
    fun j hj => exists_valuation_pow_lt_archimedean M j (inv_ne_zero hz) (hx j hj)
  choose! N hN using hN
  refine ⟨∑ j ∈ S, N j, fun j hj N' hN' => ?_⟩
  have hvz : 0 < (M.V j).valuation z := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz)
  have h1 : (M.V j).valuation x ^ N' ≤ (M.V j).valuation x ^ N j :=
    pow_le_pow_right_of_le_one' (hx j hj).le (le_trans (Finset.single_le_sum (by simp) hj) hN')
  have h2 := lt_of_le_of_lt h1 (hN j hj)
  rw [map_inv₀, inv_eq_one_div, lt_div_iff₀ hvz] at h2
  exact h2

theorem exists_separating_gaussPlace_finset (hc : CharP κ l) (i : Fin M.n) (S : Finset (Fin M.n)) (hiS : i ∉ S) :
    ∃ x : F, 1 < (M.V i).valuation x ∧ ∀ j ∈ S, (M.V j).valuation x < 1 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨((l : ℕ) : F)⁻¹, ?_, by simp⟩
    rw [map_inv₀, one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (prime_natCast_ne_zero_functionField b)))]
    exact valuation_prime_lt_one₂ M i hc
  | insert k S hk ih =>
    rw [Finset.mem_insert, not_or] at hiS
    obtain ⟨y, hyi, hyS⟩ := ih hiS.2
    obtain ⟨z, hzi, hzk⟩ := exists_separating_two_gaussPlaces M hiS.1
    by_cases hyk : (M.V k).valuation y < 1
    · refine ⟨y, hyi, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hyk
      · exact hyS j hj
    have hz0 : z ≠ 0 := by rintro rfl; simp at hzi
    obtain ⟨N, hN⟩ := exists_uniform_valuation_pow_mul_lt_one M S hz0 hyS
    have hNS := fun j hj => hN j hj (N + 1) (Nat.le_succ N)
    rcases eq_or_lt_of_le (not_lt.1 hyk) with hyk1 | hyk1
    · refine ⟨y ^ (N + 1) * z, ?_, fun j hj => ?_⟩
      · rw [map_mul, map_pow]
        exact lt_of_lt_of_le hzi (le_mul_of_one_le_left' (one_le_pow_of_one_le' hyi.le _))
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [map_mul, map_pow, ← hyk1, one_pow, one_mul]; exact hzk
        · rw [map_mul, map_pow]; exact hNS j hj
    · set w := y ^ (N + 1) with hw
      have hwi : 1 < (M.V i).valuation w := by rw [hw, map_pow]; exact one_lt_pow' hyi (by omega)
      have hwk : 1 < (M.V k).valuation w := by rw [hw, map_pow]; exact one_lt_pow' hyk1 (by omega)
      have big : ∀ u : Fin M.n, 1 < (M.V u).valuation w → (M.V u).valuation (1 + w) = (M.V u).valuation w :=
        fun u h => Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact h)
      have small : ∀ u : Fin M.n, (M.V u).valuation w < 1 → (M.V u).valuation (1 + w) = 1 :=
        fun u h => by rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact h), map_one]
      have hw0 : ∀ u : Fin M.n, 1 < (M.V u).valuation w → (M.V u).valuation w ≠ 0 :=
        fun u h => ne_of_gt (lt_trans zero_lt_one h)
      refine ⟨w * z / (1 + w), ?_, fun j hj => ?_⟩
      · rw [map_div₀, map_mul, big i hwi, mul_div_cancel_left₀ _ (hw0 i hwi)]; exact hzi
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [map_div₀, map_mul, big _ hwk, mul_div_cancel_left₀ _ (hw0 _ hwk)]; exact hzk
        · have hwj : (M.V j).valuation w < 1 := by
            rw [hw, map_pow]; exact pow_lt_one' (hyS j hj) (by omega)
          rw [map_div₀, map_mul, small j hwj, div_one, hw, map_pow]; exact hNS j hj

end
end PadicSections.G.LocalCurveModels
