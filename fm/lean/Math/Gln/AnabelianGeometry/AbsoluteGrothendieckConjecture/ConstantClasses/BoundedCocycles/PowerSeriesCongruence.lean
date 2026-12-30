import Mathlib

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles
open PowerSeries
noncomputable section

variable {R : Type} [CommRing R] {m : ℕ}

def matrixModXPow (k : ℕ) (E F : Matrix (Fin m) (Fin m) (PowerSeries R)) : Prop :=
  ∀ i l, (X : PowerSeries R) ^ k ∣ E i l - F i l

theorem matrixModXPow_refl (k : ℕ) (E : Matrix (Fin m) (Fin m) (PowerSeries R)) : matrixModXPow k E E := by
  intro i l; simp

theorem matrixModXPow_symm {k : ℕ} {E F : Matrix (Fin m) (Fin m) (PowerSeries R)} (h : matrixModXPow k E F) : matrixModXPow k F E := by
  intro i l; rw [← neg_sub]; exact (h i l).neg_right

theorem matrixModXPow_trans {k : ℕ} {E F G : Matrix (Fin m) (Fin m) (PowerSeries R)} (h : matrixModXPow k E F)
    (h' : matrixModXPow k F G) : matrixModXPow k E G := by
  intro i l
  have : E i l - G i l = (E i l - F i l) + (F i l - G i l) := by ring
  rw [this]; exact dvd_add (h i l) (h' i l)

theorem matrixModXPow_mono {k k' : ℕ} (hk : k' ≤ k) {E F : Matrix (Fin m) (Fin m) (PowerSeries R)}
    (h : matrixModXPow k E F) : matrixModXPow k' E F := fun i l => (pow_dvd_pow _ hk).trans (h i l)

theorem matrixModXPow_add {k : ℕ} {E F E' F' : Matrix (Fin m) (Fin m) (PowerSeries R)} (h : matrixModXPow k E F)
    (h' : matrixModXPow k E' F') : matrixModXPow k (E + E') (F + F') := by
  intro i l
  have : (E + E') i l - (F + F') i l = (E i l - F i l) + (E' i l - F' i l) := by
    simp only [Matrix.add_apply]; ring
  rw [this]; exact dvd_add (h i l) (h' i l)

theorem matrixModXPow_mul_left {k : ℕ} (A : Matrix (Fin m) (Fin m) (PowerSeries R))
    {E F : Matrix (Fin m) (Fin m) (PowerSeries R)} (h : matrixModXPow k E F) : matrixModXPow k (A * E) (A * F) := by
  intro i l
  have : (A * E) i l - (A * F) i l = ∑ r, A i r * (E r l - F r l) := by
    simp only [Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib]
  rw [this]; exact Finset.dvd_sum fun r _ => dvd_mul_of_dvd_right (h r l) _

theorem matrixModXPow_mul_right {k : ℕ} (A : Matrix (Fin m) (Fin m) (PowerSeries R))
    {E F : Matrix (Fin m) (Fin m) (PowerSeries R)} (h : matrixModXPow k E F) : matrixModXPow k (E * A) (F * A) := by
  intro i l
  have : (E * A) i l - (F * A) i l = ∑ r, (E i r - F i r) * A r l := by
    simp only [Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib]
  rw [this]; exact Finset.dvd_sum fun r _ => dvd_mul_of_dvd_left (h i r) _

theorem matrixModXPow_map {k : ℕ} (f : R →+* R) {E F : Matrix (Fin m) (Fin m) (PowerSeries R)} (h : matrixModXPow k E F) :
    matrixModXPow k (E.map (PowerSeries.map f)) (F.map (PowerSeries.map f)) := by
  intro i l
  have h1 := map_dvd (PowerSeries.map f) (h i l)
  simpa [map_pow, PowerSeries.map_X, map_sub] using h1

theorem matrixModXPow_iff {k : ℕ} {E F : Matrix (Fin m) (Fin m) (PowerSeries R)} :
    matrixModXPow k E F ↔ ∀ i l, ∀ j < k, coeff j (E i l) = coeff j (F i l) := by
  unfold matrixModXPow
  simp only [PowerSeries.X_pow_dvd_iff, map_sub, sub_eq_zero]

theorem cc_coeff_low {k : ℕ} (a r : PowerSeries R) (h : (X : PowerSeries R) ^ k ∣ r) :
    coeff k (a * r) = constantCoeff a * coeff k r := by
  obtain ⟨q, rfl⟩ := h
  rw [mul_left_comm, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  simp [map_mul]

theorem cc_mat_low {k : ℕ} (A Rm : Matrix (Fin m) (Fin m) (PowerSeries R)) (h : matrixModXPow k Rm 0) :
    (A * Rm).map (coeff k) = A.map constantCoeff * Rm.map (coeff k) := by
  ext i l
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ => cc_coeff_low _ _ ?_
  simpa using h r l

end
end AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles
