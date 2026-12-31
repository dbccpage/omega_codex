import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.ExtensionDegreeBound

open Polynomial

theorem deg_bound {p : ℕ} (hp : p.Prime) {F K : Type} [Field F] [Field K] [Algebra F K] [CharP F p]
    [FiniteDimensional F K] (a : F) (ha : ∀ u : F, u ^ p ≠ a) (m : K) (i : ℕ)
    (hm : m ^ p ^ i = algebraMap F K a) (hd : Module.finrank F K < p ^ i) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have : ExpChar F p := ExpChar.prime hp
  have hsep1 : (minpoly F m).natSepDegree = 1 :=
    (minpoly.natSepDegree_eq_one_iff_pow_mem p).2 ⟨i, a, hm.symm⟩
  obtain ⟨j, y, hmin⟩ := (minpoly.natSepDegree_eq_one_iff_eq_X_pow_sub_C p).1 hsep1
  have hint : IsIntegral F m := Algebra.IsIntegral.isIntegral m
  have hdeg : (minpoly F m).natDegree = p ^ j := by
    rw [hmin, natDegree_X_pow_sub_C]
  have hle := minpoly.natDegree_le (A := F) m
  rw [hdeg] at hle
  have hji : j < i := (Nat.pow_lt_pow_iff_right hp.one_lt).1 (lt_of_le_of_lt hle hd)
  have hy : m ^ p ^ j = algebraMap F K y := by
    have := minpoly.aeval F m
    rw [hmin] at this
    simpa [sub_eq_zero] using this
  obtain ⟨r, hr⟩ : ∃ r, i = j + r + 1 := ⟨i - j - 1, by omega⟩
  have h2 : m ^ p ^ i = algebraMap F K ((y ^ p ^ r) ^ p) := by
    rw [hr, pow_succ, pow_add, pow_mul, pow_mul, hy, ← map_pow, ← map_pow]
  rw [hm] at h2
  exact ha _ ((algebraMap F K).injective h2).symm

end PadicSections.G.ExtensionDegreeBound
