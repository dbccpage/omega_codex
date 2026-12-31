import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem exists_eval_eq_pow_mul_coeff_zero_ne {A E : Type} [Field A] [Field E] (α : A →+* E) (t : E) (p : A[X]) (hp : p ≠ 0) :
    ∃ (n : ℕ) (r : A[X]), r.coeff 0 ≠ 0 ∧ p.eval₂ α t = t ^ n * r.eval₂ α t := by
  obtain ⟨r, hr, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  refine ⟨p.rootMultiplicity 0, r, ?_, ?_⟩
  · intro h0
    apply hnd
    rw [map_zero, sub_zero]
    exact Polynomial.X_dvd_iff.2 h0
  · conv_lhs => rw [hr]
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_pow]

theorem valuation_eval_eq_one_of_coeff_zero_ne {A E : Type} [Field A] [Field E] (α : A →+* E) (t : E) (R : ValuationSubring E)
    (hA : ∀ a, α a ∈ R) (ht : R.valuation t < 1) (r : A[X]) (hr : r.coeff 0 ≠ 0) :
    R.valuation (r.eval₂ α t) = 1 := by
  have hdiv : X ∣ r - C (r.coeff 0) := Polynomial.X_dvd_iff.2 (by simp)
  obtain ⟨s, hs⟩ := hdiv
  have hs' : r.eval₂ α t = α (r.coeff 0) + t * s.eval₂ α t := by
    have := congrArg (Polynomial.eval₂ α t) hs
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul,
      Polynomial.eval₂_X] at this
    linear_combination this
  have hsR : s.eval₂ α t ∈ R := by
    rw [Polynomial.eval₂_eq_sum_range]
    exact R.toSubring.sum_mem fun i _ => R.toSubring.mul_mem (hA _) (R.toSubring.pow_mem ((R.valuation_le_one_iff t).1 ht.le) _)
  have hu : R.valuation (α (r.coeff 0)) = 1 := by
    have h0 : α (r.coeff 0) ≠ 0 := (map_ne_zero α).2 hr
    apply le_antisymm ((R.valuation_le_one_iff _).2 (hA _))
    have h1 := (R.valuation_le_one_iff _).2 (hA (r.coeff 0)⁻¹)
    rw [map_inv₀, map_inv₀] at h1
    have hne : R.valuation (α (r.coeff 0)) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
    exact (inv_le_one₀ (zero_lt_iff.2 hne)).1 h1
  rw [hs']
  have hlt : R.valuation (t * s.eval₂ α t) < R.valuation (α (r.coeff 0)) := by
    rw [hu, Valuation.map_mul]
    calc R.valuation t * R.valuation (s.eval₂ α t) ≤ R.valuation t * 1 :=
          by gcongr; exact (R.valuation_le_one_iff _).2 hsR
      _ < 1 := by rw [mul_one]; exact ht
  rw [Valuation.map_add_eq_of_lt_left _ hlt, hu]

theorem exists_eval_eq_of_mem_closure {A E : Type} [Field A] [Field E] (α : A →+* E) (t : E) {y : E}
    (hy : y ∈ Subring.closure (Set.range α ∪ {t})) : ∃ p : A[X], p.eval₂ α t = y := by
  have hle : Subring.closure (Set.range α ∪ {t}) ≤ (Polynomial.eval₂RingHom α t).range := by
    rw [Subring.closure_le]
    rintro _ (⟨a, rfl⟩ | h)
    · exact ⟨C a, by simp⟩
    · rw [Set.mem_singleton_iff] at h
      exact ⟨X, by simp [h]⟩
  obtain ⟨p, hp⟩ := hle hy
  exact ⟨p, hp⟩

theorem pow_mul_div_pow_mul_mem_iff_le {A E : Type} [Field A] [Field E] (α : A →+* E) (t : E) (R : ValuationSubring E)
    (hA : ∀ a, α a ∈ R) (ht : R.valuation t < 1) (ht0 : t ≠ 0) {n m : ℕ} {r s : A[X]}
    (hr : r.coeff 0 ≠ 0) (hs : s.coeff 0 ≠ 0) :
    t ^ n * r.eval₂ α t / (t ^ m * s.eval₂ α t) ∈ R ↔ m ≤ n := by
  have hur := valuation_eval_eq_one_of_coeff_zero_ne α t R hA ht r hr
  have hus := valuation_eval_eq_one_of_coeff_zero_ne α t R hA ht s hs
  have hv0 : 0 < R.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0)
  rw [← R.valuation_le_one_iff, map_div₀, map_mul, map_mul, hur, hus, mul_one, mul_one,
    map_pow, map_pow]
  have hm0 : 0 < R.valuation t ^ m := pow_pos hv0 m
  rw [div_le_one₀ hm0]
  exact pow_le_pow_iff_right_of_lt_one₀ hv0 ht

theorem mem_iff_mem_of_mem_closure_simple {A E : Type} [Field A] [Field E] (α : A →+* E) (t : E) (R R' : ValuationSubring E)
    (hA : ∀ a, α a ∈ R) (hA' : ∀ a, α a ∈ R') (ht : R.valuation t < 1) (ht' : R'.valuation t < 1)
    (hT : ∀ p : A[X], p ≠ 0 → p.eval₂ α t ≠ 0) {e : E}
    (he : e ∈ Subfield.closure (Set.range α ∪ {t})) : e ∈ R ↔ e ∈ R' := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 he
  obtain ⟨p, rfl⟩ := exists_eval_eq_of_mem_closure α t hy
  obtain ⟨q, rfl⟩ := exists_eval_eq_of_mem_closure α t hz
  have ht0 : t ≠ 0 := by
    have := hT X X_ne_zero
    simpa using this
  by_cases hq : q = 0
  · subst hq; simp
  by_cases hp : p = 0
  · subst hp; simp
  obtain ⟨n, r, hr, hpr⟩ := exists_eval_eq_pow_mul_coeff_zero_ne α t p hp
  obtain ⟨m, s, hs, hqs⟩ := exists_eval_eq_pow_mul_coeff_zero_ne α t q hq
  rw [hpr, hqs, pow_mul_div_pow_mul_mem_iff_le α t R hA ht ht0 hr hs, pow_mul_div_pow_mul_mem_iff_le α t R' hA' ht' ht0 hr hs]

end G
end PadicSections
