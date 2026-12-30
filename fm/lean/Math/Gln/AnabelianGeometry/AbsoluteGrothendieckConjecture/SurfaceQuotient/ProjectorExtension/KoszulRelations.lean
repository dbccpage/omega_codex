import Mathlib

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open MvPowerSeries

section
variable {σ R : Type} [CommRing R]

theorem ex_coeff_X_mul (j : σ) (e : σ →₀ ℕ) (z : MvPowerSeries σ R) :
    coeff (Finsupp.single j 1 + e) (X j * z) = coeff e z := by
  rw [X_def, coeff_add_monomial_mul, one_mul]

theorem ex_X_coeff_zero (i : σ) (a : MvPowerSeries σ R) (e : σ →₀ ℕ) (he : e i = 0) :
    coeff e (X i * a) = 0 :=
  (X_dvd_iff.mp (dvd_mul_right (X i) a)) e he

theorem ex_k1 {i j : σ} (hij : i ≠ j) {y z : MvPowerSeries σ R} (h : X i * y = X j * z) : X i ∣ z := by
  classical
  rw [X_dvd_iff]
  intro e he
  rw [← ex_coeff_X_mul j e z, ← h]
  apply ex_X_coeff_zero
  simp [hij.symm, he]

theorem ex_mem2 (i j : σ) (f : MvPowerSeries σ R)
    (hf : ∀ e : σ →₀ ℕ, e i = 0 → e j = 0 → coeff e f = 0) :
    ∃ a b : MvPowerSeries σ R, f = X i * a + X j * b := by
  classical
  let g : MvPowerSeries σ R := fun e => if e i = 0 then coeff e f else 0
  have hg : ∀ e, coeff e g = if e i = 0 then coeff e f else 0 := fun e => rfl
  have h1 : X i ∣ f - g := by
    rw [X_dvd_iff]
    intro e he
    rw [map_sub, hg, if_pos he, sub_self]
  have h2 : X j ∣ g := by
    rw [X_dvd_iff]
    intro e he
    rw [hg]
    split_ifs with h
    · exact hf e h he
    · rfl
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨a, b, by rw [← ha, ← hb]; ring⟩

theorem ex_k2 {i j k : σ} (hik : i ≠ k) (hjk : j ≠ k) {c a b : MvPowerSeries σ R}
    (h : X k * c = X i * a + X j * b) : ∃ α β : MvPowerSeries σ R, c = X i * α + X j * β := by
  classical
  apply ex_mem2
  intro e hi hj
  rw [← ex_coeff_X_mul k e c, h, map_add, ex_X_coeff_zero, ex_X_coeff_zero, add_zero]
  · simp [hjk.symm, hj]
  · simp [hik.symm, hi]

theorem ex_X_ne_zero [Nontrivial R] (i : σ) : (X i : MvPowerSeries σ R) ≠ 0 := by
  classical
  intro h
  have := congrArg (coeff (Finsupp.single i 1)) h
  simp [coeff_X] at this

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
