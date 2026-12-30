import Mathlib

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros
open Finset

noncomputable def dividedDifference₂ {K : Type*} [Field K] [DecidableEq K] (s : Finset K) (φ : K → K) : K :=
  ∑ x ∈ s, φ x * (∏ y ∈ s.erase x, (x - y))⁻¹

section
variable {K : Type*} [Field K] [DecidableEq K]

theorem dividedDifference_add (s : Finset K) (φ ψ : K → K) :
    dividedDifference₂ s (fun x : K => φ x + ψ x) = dividedDifference₂ s φ + dividedDifference₂ s ψ := by
  unfold dividedDifference₂; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring

theorem dividedDifference_const_mul (s : Finset K) (c : K) (φ : K → K) :
    dividedDifference₂ s (fun x : K => c * φ x) = c * dividedDifference₂ s φ := by
  unfold dividedDifference₂; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring

theorem dividedDifference_insert_sub_mul (s : Finset K) (a : K) (ha : a ∉ s) (φ : K → K) :
    dividedDifference₂ (insert a s) (fun x : K => (x - a) * φ x) = dividedDifference₂ s φ := by
  unfold dividedDifference₂
  rw [Finset.sum_insert ha]; simp only [sub_self, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxa : x ≠ a := fun h => ha (h ▸ hx)
  rw [Finset.erase_insert_of_ne (Ne.symm hxa), Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
  have h1 : x - a ≠ 0 := sub_ne_zero.mpr hxa
  rw [mul_inv]
  linear_combination (φ x * (∏ y ∈ s.erase x, (x - y))⁻¹) * mul_inv_cancel₀ h1

theorem dividedDifference_singleton (a : K) (φ : K → K) : dividedDifference₂ {a} φ = φ a := by
  simp [dividedDifference₂]

theorem lam_one_aux (u : Finset K) : ∀ a b : K, a ≠ b → a ∉ u → b ∉ u →
    dividedDifference₂ (insert a (insert b u)) (fun _ : K => (1 : K)) = 0 := by
  induction u using Finset.induction_on with
  | empty =>
    intro a b hab _ _
    rw [Finset.insert_empty]
    have hb : a ∉ ({b} : Finset K) := by simpa using hab
    have e1 := dividedDifference_insert_sub_mul {b} a hb (fun _ : K => (1 : K))
    have e2 := dividedDifference_insert_sub_mul {a} b (by simpa using Ne.symm hab) (fun _ : K => (1 : K))
    rw [Finset.pair_comm] at e2
    have h3 : dividedDifference₂ (insert a {b}) (fun x : K => (x - b) * 1) - dividedDifference₂ (insert a {b}) (fun x : K => (x - a) * 1) =
        (a - b) * dividedDifference₂ (insert a {b}) (fun _ : K => (1 : K)) := by
      rw [← dividedDifference_const_mul]; unfold dividedDifference₂; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e1, e2, dividedDifference_singleton, dividedDifference_singleton, sub_self] at h3
    exact (mul_eq_zero.mp h3.symm).resolve_left (sub_ne_zero.mpr hab)
  | insert c u hc ih =>
    intro a b hab ha hb
    have hac : a ≠ c := fun h => ha (h ▸ Finset.mem_insert_self _ _)
    have hbc : b ≠ c := fun h => hb (h ▸ Finset.mem_insert_self _ _)
    have ha' : a ∉ u := fun h => ha (Finset.mem_insert_of_mem h)
    have hb' : b ∉ u := fun h => hb (Finset.mem_insert_of_mem h)
    have hau : a ∉ insert b (insert c u) := by simp [hab, hac, ha']
    have e1 := dividedDifference_insert_sub_mul (insert b (insert c u)) a hau (fun _ : K => (1 : K))
    have hbu : b ∉ insert a (insert c u) := by simp [Ne.symm hab, hbc, hb']
    have e2 := dividedDifference_insert_sub_mul (insert a (insert c u)) b hbu (fun _ : K => (1 : K))
    rw [Finset.insert_comm] at e2
    rw [ih b c hbc hb' hc] at e1
    rw [ih a c hac ha' hc] at e2
    have h3 : dividedDifference₂ (insert a (insert b (insert c u))) (fun x : K => (x - b) * 1) -
        dividedDifference₂ (insert a (insert b (insert c u))) (fun x : K => (x - a) * 1) =
        (a - b) * dividedDifference₂ (insert a (insert b (insert c u))) (fun _ : K => (1 : K)) := by
      rw [← dividedDifference_const_mul]; unfold dividedDifference₂; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e1, e2, sub_self] at h3
    exact (mul_eq_zero.mp h3.symm).resolve_left (sub_ne_zero.mpr hab)

theorem lam_pow_succ (s : Finset K) (a : K) (ha : a ∉ s) (j : ℕ) :
    dividedDifference₂ (insert a s) (fun x : K => x ^ (j + 1)) =
      dividedDifference₂ s (fun x : K => x ^ j) + a * dividedDifference₂ (insert a s) (fun x : K => x ^ j) := by
  rw [← dividedDifference_insert_sub_mul s a ha, ← dividedDifference_const_mul, ← dividedDifference_add]
  congr 1; funext x; ring

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros
