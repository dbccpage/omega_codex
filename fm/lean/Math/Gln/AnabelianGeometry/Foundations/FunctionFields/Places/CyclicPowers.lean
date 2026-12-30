import Mathlib

noncomputable section

namespace PadicSections
namespace H

open Polynomial

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

theorem exists_valuation_pow_eq_valuation_algebraMap₂ [FiniteDimensional K F] (v : Valuation F Γ) {b : F} (hb : b ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Module.finrank K F ∧ ∃ c : K, c ≠ 0 ∧
      v b ^ m = v (algebraMap K F c) := by
  have hint : IsIntegral K b := Algebra.IsIntegral.isIntegral b
  set P := minpoly K b
  have hPm : P.Monic := minpoly.monic hint
  have hd : P.natDegree ≤ Module.finrank K F := minpoly.natDegree_le b
  set t : ℕ → F := fun i => algebraMap K F (P.coeff i) * b ^ i
  have hsum : ∑ i ∈ Finset.range (P.natDegree + 1), t i = 0 := by
    have h := minpoly.aeval K b
    rw [aeval_eq_sum_range] at h
    simpa [t, Algebra.smul_def] using h
  have hvb : v b ≠ 0 := (Valuation.ne_zero_iff v).2 hb
  have hti : ∀ i, v (t i) = v (algebraMap K F (P.coeff i)) * v b ^ i := fun i => by
    simp [t, map_mul, map_pow]
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.range (P.natDegree + 1))
    (fun i => v (t i)) ⟨0, by simp⟩
  have htd : v (t P.natDegree) ≠ 0 := by
    rw [hti, hPm.coeff_natDegree, map_one, map_one, one_mul]
    exact pow_ne_zero _ hvb
  have hti₀ : v (t i₀) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 htd) (hmax _ (by simp)))
  have hex : ∃ j ∈ Finset.range (P.natDegree + 1), j ≠ i₀ ∧ v (t i₀) ≤ v (t j) := by
    by_contra hno
    push Not at hno
    have hlt : v (∑ j ∈ (Finset.range (P.natDegree + 1)).erase i₀, t j) < v (t i₀) :=
      Valuation.map_sum_lt _ hti₀ fun j hj =>
        hno j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
    have h := Valuation.map_add_eq_of_lt_left v hlt
    rw [add_comm, Finset.sum_erase_add _ _ hi₀, hsum, map_zero] at h
    exact hti₀ h.symm
  obtain ⟨j, hj, hji, hle⟩ := hex
  have heq : v (t i₀) = v (t j) := le_antisymm hle (hmax j hj)
  have hc : ∀ i, v (t i) ≠ 0 → P.coeff i ≠ 0 := fun i hi h0 => hi (by rw [hti, h0]; simp)
  have hd₀ : i₀ ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi₀)
  have hdj : j ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have key : ∀ i l : ℕ, l < i → i ≤ P.natDegree → v (t i) ≠ 0 → v (t l) ≠ 0 →
      v (t i) = v (t l) → ∃ m : ℕ, 0 < m ∧ m ≤ Module.finrank K F ∧ ∃ c : K, c ≠ 0 ∧
        v b ^ m = v (algebraMap K F c) := by
    intro i l hli hid hi hl h
    have ci := hc i hi
    have cl := hc l hl
    refine ⟨i - l, by omega, by omega, P.coeff l / P.coeff i, div_ne_zero cl ci, ?_⟩
    have hva : v (algebraMap K F (P.coeff i)) ≠ 0 :=
      (Valuation.ne_zero_iff v).2 ((map_ne_zero_iff _ (algebraMap K F).injective).2 ci)
    have hp : v b ^ i = v b ^ (i - l) * v b ^ l := by rw [← pow_add, Nat.sub_add_cancel hli.le]
    rw [hti, hti, hp, ← mul_assoc] at h
    have h' := mul_right_cancel₀ (pow_ne_zero l hvb) h
    rw [map_div₀, map_div₀, eq_div_iff hva, mul_comm]
    exact h'
  rcases lt_or_gt_of_ne hji with hlt | hlt
  · exact key i₀ j hlt hd₀ hti₀ (heq ▸ hti₀) heq
  · exact key j i₀ hlt hdj (heq ▸ hti₀) hti₀ heq.symm

end
end H
end PadicSections
