import Mathlib

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros
open Polynomial

section
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

def coeffNormsLe (r : ℝ) (P : K[X]) : Prop := ∀ j : ℕ, ‖P.coeff j‖ ≤ r

def isNearMonomial (r : ℝ) (w : ℕ) (P : K[X]) : Prop := ∃ E : K[X], P = X ^ w + E ∧ coeffNormsLe r E

theorem coeffNormBound_mono {r r' : ℝ} (h : r ≤ r') {P : K[X]} (hP : coeffNormsLe r P) : coeffNormsLe r' P :=
  fun j => (hP j).trans h

theorem coeffNormBound_add {r : ℝ} {P Q : K[X]} (hP : coeffNormsLe r P) (hQ : coeffNormsLe r Q) : coeffNormsLe r (P + Q) := fun j => by
  rw [coeff_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hP j) (hQ j))

theorem coeffNormBound_mul {r : ℝ} (hr : 0 ≤ r) {P Q : K[X]} (hP : coeffNormsLe 1 P) (hQ : coeffNormsLe r Q) :
    coeffNormsLe r (P * Q) := fun j => by
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun x _ => ?_
  rw [norm_mul]
  calc ‖P.coeff x.1‖ * ‖Q.coeff x.2‖ ≤ 1 * r := mul_le_mul (hP _) (hQ _) (norm_nonneg _) zero_le_one
    _ = r := one_mul r

theorem coeffNormBound_X_pow (w : ℕ) : coeffNormsLe (1 : ℝ) ((X : K[X]) ^ w) := fun j => by
  rw [coeff_X_pow]; split_ifs <;> simp

theorem coeffNormBound_C_mul_of_norm_le_one {r : ℝ} {a : K} (ha : ‖a‖ ≤ 1) {P : K[X]} (hP : coeffNormsLe r P) :
    coeffNormsLe r (C a * P) := fun j => by
  rw [coeff_C_mul, norm_mul]
  calc ‖a‖ * ‖P.coeff j‖ ≤ 1 * r := mul_le_mul ha (hP j) (norm_nonneg _) zero_le_one
    _ = r := one_mul r

theorem coeffNormBound_C_mul_of_norm_le {r : ℝ} {a : K} (ha : ‖a‖ ≤ r) {P : K[X]} (hP : coeffNormsLe 1 P) :
    coeffNormsLe r (C a * P) := fun j => by
  rw [coeff_C_mul, norm_mul]
  calc ‖a‖ * ‖P.coeff j‖ ≤ r * 1 := mul_le_mul ha (hP j) (norm_nonneg _) ((norm_nonneg a).trans ha)
    _ = r := mul_one r

theorem isNearMonomial_mul {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) {w w' : ℕ} {P Q : K[X]} (hP : isNearMonomial r w P)
    (hQ : isNearMonomial r w' Q) : isNearMonomial r (w + w') (P * Q) := by
  obtain ⟨E, rfl, hE⟩ := hP
  obtain ⟨E', rfl, hE'⟩ := hQ
  refine ⟨X ^ w * E' + X ^ w' * E + E * E', by ring, ?_⟩
  refine coeffNormBound_add (coeffNormBound_add (coeffNormBound_mul hr0 (coeffNormBound_X_pow w) hE') (coeffNormBound_mul hr0 (coeffNormBound_X_pow w') hE)) ?_
  exact coeffNormBound_mul hr0 (coeffNormBound_mono hr hE) hE'

theorem isNearMonomial_pow {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) {w : ℕ} {P : K[X]} (hP : isNearMonomial r w P) (m : ℕ) :
    isNearMonomial r (w * m) (P ^ m) := by
  induction m with
  | zero => exact ⟨0, by simp, fun j => by simp [hr0]⟩
  | succ m ih => rw [pow_succ, Nat.mul_succ]; exact isNearMonomial_mul hr0 hr ih hP

theorem nr_prod {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) {ι : Type*} (s : Finset ι) (w : ι → ℕ)
    (P : ι → K[X]) (h : ∀ i ∈ s, isNearMonomial r (w i) (P i)) : isNearMonomial r (∑ i ∈ s, w i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, fun j => by simp [hr0]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact isNearMonomial_mul hr0 hr (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros
