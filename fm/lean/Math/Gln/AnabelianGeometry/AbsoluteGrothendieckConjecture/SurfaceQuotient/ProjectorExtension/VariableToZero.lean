import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ProjectorExtension.KoszulRelations

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open MvPowerSeries

section
variable {σ R : Type} [CommRing R]

def ex_kf (i : σ) (f : MvPowerSeries σ R) : MvPowerSeries σ R := fun e => if e i = 0 then coeff e f else 0

theorem ex_kf_coeff (i : σ) (f : MvPowerSeries σ R) (e : σ →₀ ℕ) :
    coeff e (ex_kf i f) = if e i = 0 then coeff e f else 0 := rfl

theorem ex_kf_mul (i : σ) (f g : MvPowerSeries σ R) : ex_kf i (f * g) = ex_kf i f * ex_kf i g := by
  classical
  ext e
  rw [ex_kf_coeff, coeff_mul, coeff_mul]
  split_ifs with he
  · apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hi := congrArg (fun m : σ →₀ ℕ => m i) hx
    simp only [Finsupp.coe_add, Pi.add_apply] at hi
    rw [ex_kf_coeff, ex_kf_coeff, if_pos (by omega), if_pos (by omega)]
  · symm
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hi := congrArg (fun m : σ →₀ ℕ => m i) hx
    simp only [Finsupp.coe_add, Pi.add_apply] at hi
    rw [ex_kf_coeff, ex_kf_coeff]
    by_cases h1 : x.1 i = 0
    · rw [if_neg (by omega : ¬ x.2 i = 0), mul_zero]
    · rw [if_neg h1, zero_mul]

theorem ex_kf_eq_zero (i : σ) (f : MvPowerSeries σ R) : ex_kf i f = 0 ↔ X i ∣ f := by
  rw [X_dvd_iff]
  constructor
  · intro h e he
    have := congrArg (coeff e) h
    rwa [ex_kf_coeff, if_pos he, map_zero] at this
  · intro h
    ext e
    rw [ex_kf_coeff, map_zero]
    split_ifs with he
    · exact h e he
    · rfl

theorem ex_X_dvd_mul [NoZeroDivisors R] (i : σ) {a b : MvPowerSeries σ R} (h : X i ∣ a * b) :
    X i ∣ a ∨ X i ∣ b := by
  rw [← ex_kf_eq_zero, ex_kf_mul] at h
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl ((ex_kf_eq_zero i a).mp h)
  · exact Or.inr ((ex_kf_eq_zero i b).mp h)

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
