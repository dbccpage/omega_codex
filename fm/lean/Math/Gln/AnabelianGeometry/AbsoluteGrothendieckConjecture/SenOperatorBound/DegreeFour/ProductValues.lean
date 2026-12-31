import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.DegreeFour.HomogeneousForms
namespace AbsoluteGrothendieck.SenOperatorTraceBound.De
open AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime] {R : ℕ}

theorem ev2_mul0_eq_ev1_mul_ev1 {x y : W0 R 4 → ℂ_[p]} (hx : Low p 1 x) (hy : Low p 1 y) (φ ψ : Fin R → ℂ_[p]) :
    ev2 p (truncMul x y) φ ψ = ev1 p x φ * ev1 p y ψ := by
  have h0 : x emptyWord = 0 := hx _ (by simp)
  have h0' : y emptyWord = 0 := hy _ (by simp)
  simp only [ev2, ev1, mul0_apply_s2, h0, h0', zero_mul, mul_zero, zero_add, add_zero]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem ev4_mul31 {x y : W0 R 4 → ℂ_[p]} (hx : Low p 3 x) (hy : Low p 1 y)
    (φ ψ η ω : Fin R → ℂ_[p]) : ev4 p (truncMul x y) φ ψ η ω = ev3 p x φ ψ η * ev1 p y ω := by
  have h0 : x emptyWord = 0 := hx _ (by simp)
  have h1 : ∀ i, x (s1 i) = 0 := fun i => hx _ (by simp)
  have h2 : ∀ i j, x (s2 i j) = 0 := fun i j => hx _ (by simp)
  have h0' : y emptyWord = 0 := hy _ (by simp)
  simp only [ev4, ev3, ev1, mul0_w4, h0, h1, h2, h0', zero_mul, mul_zero, zero_add, add_zero]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem ev4_mul13 {x y : W0 R 4 → ℂ_[p]} (hx : Low p 1 x) (hy : Low p 3 y)
    (φ ψ η ω : Fin R → ℂ_[p]) : ev4 p (truncMul x y) φ ψ η ω = ev1 p x φ * ev3 p y ψ η ω := by
  have h0 : x emptyWord = 0 := hx _ (by simp)
  have h1 : ∀ i, y (s1 i) = 0 := fun i => hy _ (by simp)
  have h2 : ∀ i j, y (s2 i j) = 0 := fun i j => hy _ (by simp)
  have h0' : y emptyWord = 0 := hy _ (by simp)
  simp only [ev4, ev3, ev1, mul0_w4, h0, h1, h2, h0', zero_mul, mul_zero, zero_add, add_zero]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem ev2_eq_zero_of_low_three {y : W0 R 4 → ℂ_[p]} (hy : Low p 3 y) (φ ψ : Fin R → ℂ_[p]) : ev2 p y φ ψ = 0 := by
  have h2 : ∀ i j, y (s2 i j) = 0 := fun i j => hy _ (by simp)
  simp [ev2, h2]

theorem ev1_eq_zero_of_low_two {y : W0 R 4 → ℂ_[p]} (hy : Low p 2 y) (φ : Fin R → ℂ_[p]) : ev1 p y φ = 0 := by
  have h1 : ∀ i, y (s1 i) = 0 := fun i => hy _ (by simp)
  simp [ev1, h1]

theorem ev1_add_left (x y : W0 R 4 → ℂ_[p]) (φ : Fin R → ℂ_[p]) :
    ev1 p (x + y) φ = ev1 p x φ + ev1 p y φ := by
  simp only [ev1, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem ev1_smul_left (a : ℂ_[p]) (x : W0 R 4 → ℂ_[p]) (φ : Fin R → ℂ_[p]) :
    ev1 p (a • x) φ = a * ev1 p x φ := by
  simp only [ev1, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

end
end AbsoluteGrothendieck.SenOperatorTraceBound.De
