import Mathlib

namespace PadicSections
namespace G
namespace Hzk

variable {C : Type} [CommRing C]

theorem isUnit_of_notMem_span_nilpotent_maximal {π x : C} (hM : (Ideal.span {π}).IsMaximal) (hn : IsNilpotent π)
    (hx : x ∉ Ideal.span {π}) : IsUnit x := by
  have h1 : Ideal.span {π} ⊔ Ideal.span {x} = ⊤ := by
    apply hM.1.2
    refine lt_of_le_of_ne le_sup_left ?_
    intro h
    apply hx
    rw [h]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)
  have h2 : (1 : C) ∈ Ideal.span {π} ⊔ Ideal.span {x} := by rw [h1]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h2
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  have hnil : IsNilpotent (-(c * π)) := (Commute.all c π).isNilpotent_mul_left hn |>.neg
  have hu : IsUnit (-(c * π) + 1) := hnil.isUnit_add_one
  have : -(c * π) + 1 = d * x := by rw [← hab]; ring
  rw [this] at hu
  exact isUnit_of_mul_isUnit_right hu

theorem mem_span_pow_or_eq_pow_mul_unit {π : C} (hM : (Ideal.span {π}).IsMaximal) (hn : IsNilpotent π) (y : C) :
    ∀ j : ℕ, y ∈ Ideal.span {π ^ j} ∨ ∃ i < j, ∃ u : C, IsUnit u ∧ y = π ^ i * u := by
  intro j
  induction j with
  | zero => left; simp
  | succ j ih =>
    rcases ih with h | ⟨i, hi, u, hu, rfl⟩
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp h
      by_cases hc : c ∈ Ideal.span {π}
      · left
        obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hc
        exact Ideal.mem_span_singleton'.mpr ⟨d, by ring⟩
      · right
        exact ⟨j, Nat.lt_succ_self j, c, isUnit_of_notMem_span_nilpotent_maximal hM hn hc, by ring⟩
    · right
      exact ⟨i, Nat.lt_succ_of_lt hi, u, hu, rfl⟩

theorem exists_pow_mem_and_le_span_pow {π : C} (hM : (Ideal.span {π}).IsMaximal) (hn : IsNilpotent π)
    (I : Ideal C) : ∃ m : ℕ, π ^ m ∈ I ∧ I ≤ Ideal.span {π ^ m} := by
  classical
  have hex : ∃ m : ℕ, π ^ m ∈ I := by
    obtain ⟨k, hk⟩ := hn
    exact ⟨k, by rw [hk]; exact I.zero_mem⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro y hy
  rcases mem_span_pow_or_eq_pow_mul_unit hM hn y (Nat.find hex) with h | ⟨i, hi, u, hu, rfl⟩
  · exact h
  · exfalso
    apply Nat.find_min hex hi
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have : π ^ i = π ^ i * u * v := by rw [mul_assoc, hv, mul_one]
    rw [this]
    exact I.mul_mem_right v hy

theorem mem_span_of_pow_mul_eq_zero_of_flat {A : Type} [CommRing A] [Algebra A C] [Module.Flat A C] (t : A) (e : ℕ)
    (hA : ∀ b : A, t ^ e * b = 0 → b ∈ Ideal.span {t}) (u : C)
    (hu : algebraMap A C t ^ e * u = 0) : u ∈ Ideal.span {algebraMap A C t} := by
  have h0 : ∑ _i : Fin 1, (t ^ e) • u = 0 := by
    simp only [Finset.univ_unique, Finset.sum_singleton, Algebra.smul_def, map_pow]
    exact hu
  obtain ⟨k, a, y, hx, hf⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Fin 1 => t ^ e) (x := fun _ : Fin 1 => u) h0
  have hx0 : u = ∑ j, a 0 j • y j := hx 0
  rw [hx0]
  refine Ideal.sum_mem _ (fun j _ => ?_)
  have hj : t ^ e * a 0 j = 0 := by simpa using hf j
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hA _ hj)
  rw [← hb, Algebra.smul_def, map_mul]
  exact Ideal.mem_span_singleton'.mpr ⟨algebraMap A C b * y j, by ring⟩

end Hzk
end G
end PadicSections
