import Mathlib

namespace PadicSections
namespace G
open Polynomial

theorem exists_eq_X_pow_mul_iterate_divX_add {R : Type*} [CommRing R] (p : R[X]) :
    ∀ m : ℕ, ∃ l : R[X], p = X ^ m * (divX^[m] p) + l ∧ l.degree < m := by
  intro m
  induction m with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨l, hl, hd⟩ := ih
    refine ⟨l + C ((divX^[m] p).coeff 0) * X ^ m, ?_, ?_⟩
    · have h := X_mul_divX_add (divX^[m] p)
      rw [Function.iterate_succ_apply']
      calc p = X ^ m * (divX^[m] p) + l := hl
        _ = X ^ m * (X * divX (divX^[m] p) + C ((divX^[m] p).coeff 0)) + l := by rw [h]
        _ = _ := by ring
    · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_lt_of_le hd (by exact_mod_cast Nat.le_succ m)
      · refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
        exact_mod_cast Nat.lt_succ_self m

theorem coeff_iterate_divX₂ {R : Type*} [CommRing R] (p : R[X]) (k n : ℕ) :
    (divX^[k] p).coeff n = p.coeff (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_divX, ih]
    congr 1
    omega

theorem isIntegral_aeval_iterate_divX {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (x : S) (p : R[X])
    (hp : aeval x p = 0) : ∀ m, IsIntegral R (aeval x (divX^[m] p)) := by
  have key : ∀ m, IsIntegral R (aeval x (divX^[m + 1] p)) →
      IsIntegral R (aeval x (divX^[m] p)) := by
    intro m hm
    set y := aeval x (divX^[m + 1] p) with hy
    have hrel : aeval x (divX^[m] p) = x * y + algebraMap R S ((divX^[m] p).coeff 0) := by
      have h := X_mul_divX_add (divX^[m] p)
      have h' := congrArg (aeval x) h
      simp only [map_add, map_mul, aeval_X, aeval_C] at h'
      rw [hy, Function.iterate_succ_apply', ← h']
    rw [hrel]
    refine IsIntegral.add ?_ isIntegral_algebraMap
    by_cases hy0 : y = 0
    · rw [hy0, mul_zero]; exact isIntegral_zero
    let B := integralClosure R S
    obtain ⟨l, hl, hd⟩ := exists_eq_X_pow_mul_iterate_divX_add p (m + 1)
    let yB : B := ⟨y, hm⟩
    have hyB : yB ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
    let r : B[X] := C yB * X ^ (m + 1) + l.map (algebraMap R B)
    have hdl : (l.map (algebraMap R B)).degree < (C yB * X ^ (m + 1)).degree := by
      rw [degree_C_mul_X_pow _ hyB]
      exact lt_of_le_of_lt (degree_map_le) hd
    have hlc : r.leadingCoeff = yB := by
      simp only [r]
      rw [leadingCoeff_add_of_degree_lt' hdl]
      simp
    have hr : aeval x r = 0 := by
      have h1 : aeval x p = aeval x (X ^ (m + 1) * (divX^[m + 1] p) + l) := by rw [← hl]
      simp only [r, map_add, map_mul, aeval_C, aeval_X_pow, aeval_map_algebraMap]
      rw [hp, map_add, map_mul, aeval_X_pow] at h1
      rw [← hy] at h1
      have : algebraMap B S yB = y := rfl
      rw [this]
      linear_combination -h1
    have h2 := isIntegral_leadingCoeff_smul r x hr
    rw [hlc] at h2
    have h3 : IsIntegral R (yB • x) := isIntegral_trans (A := B) _ h2
    have : yB • x = y * x := rfl
    rw [this, mul_comm] at h3
    exact h3
  have top : ∀ m, p.natDegree < m → IsIntegral R (aeval x (divX^[m] p)) := by
    intro m hm
    have : divX^[m] p = 0 := by
      ext n
      rw [coeff_iterate_divX₂, coeff_zero]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [this, map_zero]; exact isIntegral_zero
  have down : ∀ k m, m + k = p.natDegree + 1 → IsIntegral R (aeval x (divX^[m] p)) := by
    intro k
    induction k with
    | zero => intro m hm; exact top m (by omega)
    | succ k ih => intro m hm; exact key m (ih (m + 1) (by omega))
  intro m
  by_cases hm : p.natDegree < m
  · exact top m hm
  · exact down (p.natDegree + 1 - m) m (by omega)

end G
end PadicSections
