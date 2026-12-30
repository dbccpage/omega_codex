import Mathlib
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.HeckeCharacters

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem ultrametric_norm_sub_le_max₁₁ {F : Type} [NormedField F] [IsUltrametricDist F] (x y : F) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])

theorem completeHomogeneous_pair_eq_sum {R : Type} [CommRing R] (a b : R) (k : ℕ) :
    hC ({a, b} : Multiset R) k = ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i) := by
  simp only [hC, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem completeHomogeneous_pair_succ {R : Type} [CommRing R] (a b : R) (k : ℕ) :
    hC ({a, b} : Multiset R) (k + 1) = a ^ (k + 1) + b * hC ({a, b} : Multiset R) k := by
  rw [completeHomogeneous_pair_eq_sum, completeHomogeneous_pair_eq_sum, Finset.sum_range_succ, Finset.mul_sum, Nat.sub_self, pow_zero,
    mul_one, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have : k + 1 - i = (k - i) + 1 := by simp at hi; omega
  rw [this, pow_succ]; ring

theorem completeHomogeneous_pair_add_two {R : Type} [CommRing R] (a b : R) (k : ℕ) :
    hC ({a, b} : Multiset R) (k + 2) =
      (a + b) * hC ({a, b} : Multiset R) (k + 1) - a * b * hC ({a, b} : Multiset R) k := by
  have h1 := completeHomogeneous_pair_succ a b (k + 1)
  have h2 := completeHomogeneous_pair_succ a b k
  rw [h1, h2]; ring

theorem completeHomogeneous_pair_zero {R : Type} [CommRing R] (a b : R) : hC ({a, b} : Multiset R) 0 = 1 := by
  rw [completeHomogeneous_pair_eq_sum]; simp

theorem completeHomogeneous_pair_one {R : Type} [CommRing R] (a b : R) : hC ({a, b} : Multiset R) 1 = a + b := by
  rw [completeHomogeneous_pair_eq_sum]; simp [Finset.sum_range_succ]; ring

theorem norm_completeHomogeneous_pair_sub_succ_le {F : Type} [NormedField F] [IsUltrametricDist F] (a b : F) (r : ℝ)
    (hab : a * b = 1) (ht : ‖a + b - 2‖ ≤ r) (hr : r ≤ 1) (h2 : ‖(2 : F)‖ ≤ 1) (k : ℕ) :
    ‖hC ({a, b} : Multiset F) k‖ ≤ 1 ∧ ‖hC ({a, b} : Multiset F) k - ((k : F) + 1)‖ ≤ r := by
  have ht1 : ‖a + b‖ ≤ 1 := by
    have : a + b = (a + b - 2) + 2 := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ht.trans hr) h2)
  have hr0 : (0 : ℝ) ≤ r := (norm_nonneg _).trans ht
  have key : ∀ k : ℕ, (‖hC ({a, b} : Multiset F) k‖ ≤ 1 ∧
      ‖hC ({a, b} : Multiset F) k - ((k : F) + 1)‖ ≤ r) ∧
      (‖hC ({a, b} : Multiset F) (k + 1)‖ ≤ 1 ∧
      ‖hC ({a, b} : Multiset F) (k + 1) - (((k + 1 : ℕ) : F) + 1)‖ ≤ r) := by
    intro k
    induction k with
    | zero =>
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · rw [completeHomogeneous_pair_zero]; simp
        · rw [completeHomogeneous_pair_zero]; simpa using hr0
        · rw [completeHomogeneous_pair_one]; exact ht1
        · rw [completeHomogeneous_pair_one]
          have : a + b - ((((0 + 1 : ℕ) : F)) + 1) = a + b - 2 := by norm_num
          rw [this]; exact ht
    | succ k ihk =>
        obtain ⟨⟨i0, c0⟩, i1, c1⟩ := ihk
        refine ⟨⟨i1, c1⟩, ?_⟩
        show ‖hC ({a, b} : Multiset F) (k + 2)‖ ≤ 1 ∧
          ‖hC ({a, b} : Multiset F) (k + 2) - (((k + 1 + 1 : ℕ) : F) + 1)‖ ≤ r
        rw [completeHomogeneous_pair_add_two, hab, one_mul]
        constructor
        · refine (ultrametric_norm_sub_le_max₁₁ _ _).trans (max_le ?_ i0)
          rw [norm_mul]; exact mul_le_one₀ ht1 (norm_nonneg _) i1
        · have e : (a + b) * hC ({a, b} : Multiset F) (k + 1) - hC ({a, b} : Multiset F) k -
              (((k + 1 + 1 : ℕ) : F) + 1) =
              (a + b - 2) * hC ({a, b} : Multiset F) (k + 1) +
                (2 * (hC ({a, b} : Multiset F) (k + 1) - (((k + 1 : ℕ) : F) + 1)) -
                  (hC ({a, b} : Multiset F) k - ((k : F) + 1))) := by push_cast; ring
          rw [e]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · rw [norm_mul]
            calc ‖a + b - 2‖ * ‖hC ({a, b} : Multiset F) (k + 1)‖ ≤ r * 1 :=
                  mul_le_mul ht i1 (norm_nonneg _) hr0
              _ = r := mul_one r
          · refine (ultrametric_norm_sub_le_max₁₁ _ _).trans (max_le ?_ c0)
            rw [norm_mul]
            calc ‖(2 : F)‖ * ‖hC ({a, b} : Multiset F) (k + 1) - (((k + 1 : ℕ) : F) + 1)‖ ≤ 1 * r :=
                  mul_le_mul h2 c1 (norm_nonneg _) zero_le_one
              _ = r := one_mul r
  exact (key k).1

end FunctionFieldLFunctionRoots
end G
end PadicSections
