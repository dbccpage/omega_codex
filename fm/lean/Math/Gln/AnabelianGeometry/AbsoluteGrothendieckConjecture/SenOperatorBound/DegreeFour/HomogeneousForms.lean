import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.TruncatedSeries.Multiplication
namespace AbsoluteGrothendieck.SenOperatorTraceBound.De
open AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime] {R : ℕ}

def quadraticPartLinearForm (φ ψ : Fin R → ℂ_[p]) : (W0 R 4 → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] where
  toFun y := ev2 p y φ ψ
  map_add' x y := by simp only [ev2, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [ev2, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]
def cubicPartLinearForm (φ ψ χ : Fin R → ℂ_[p]) : (W0 R 4 → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] where
  toFun y := ev3 p y φ ψ χ
  map_add' x y := by simp only [ev3, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [ev3, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]
def quarticPartLinearForm (φ ψ χ ω : Fin R → ℂ_[p]) : (W0 R 4 → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] where
  toFun y := ev4 p y φ ψ χ ω
  map_add' x y := by simp only [ev4, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [ev4, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem ev2L_apply (φ ψ : Fin R → ℂ_[p]) (y : W0 R 4 → ℂ_[p]) : quadraticPartLinearForm p φ ψ y = ev2 p y φ ψ := rfl
theorem ev3L_apply (φ ψ χ : Fin R → ℂ_[p]) (y : W0 R 4 → ℂ_[p]) :
    cubicPartLinearForm p φ ψ χ y = ev3 p y φ ψ χ := rfl
theorem ev4L_apply (φ ψ χ ω : Fin R → ℂ_[p]) (y : W0 R 4 → ℂ_[p]) :
    quarticPartLinearForm p φ ψ χ ω y = ev4 p y φ ψ χ ω := rfl

theorem low_add_of_low {d : ℕ} {x y : W0 R 4 → ℂ_[p]} (hx : Low p d x) (hy : Low p d y) :
    Low p d (x + y) := fun w hw => by simp [hx w hw, hy w hw]
theorem low_smul_of_low {d : ℕ} (a : ℂ_[p]) {x : W0 R 4 → ℂ_[p]} (hx : Low p d x) :
    Low p d (a • x) := fun w hw => by simp [hx w hw]
theorem low_of_le_of_low {d d' : ℕ} (h : d' ≤ d) {x : W0 R 4 → ℂ_[p]} (hx : Low p d x) :
    Low p d' x := fun w hw => hx w (by omega)
theorem low_add_mul0 {a b : ℕ} {x y : W0 R 4 → ℂ_[p]} (hx : Low p a x) (hy : Low p b y) :
    Low p (a + b) (truncMul x y) := by
  intro w hw
  rw [truncMul_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : (w.1.take i).length < a
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by simp only [List.length_take, List.length_drop] at h ⊢; omega), mul_zero]

variable {K : Type} [CommRing K]
theorem mul0_apply_s1 (x y : W0 R 4 → K) (i : Fin R) :
    truncMul x y (s1 i) = x emptyWord * y (s1 i) + x (s1 i) * y emptyWord := by
  simp [truncMul_apply, Finset.sum_range_succ]
theorem mul0_apply_s2 (x y : W0 R 4 → K) (i j : Fin R) :
    truncMul x y (s2 i j) = x emptyWord * y (s2 i j) + x (s1 i) * y (s1 j) + x (s2 i j) * y emptyWord := by
  simp [truncMul_apply, Finset.sum_range_succ]
theorem mul0_w4 (x y : W0 R 4 → K) (i j k l : Fin R) :
    truncMul x y (s4 i j k l) = x emptyWord * y (s4 i j k l) + x (s1 i) * y (s3 j k l) +
      x (s2 i j) * y (s2 k l) + x (s3 i j k) * y (s1 l) + x (s4 i j k l) * y emptyWord := by
  simp [truncMul_apply, Finset.sum_range_succ]

end
end AbsoluteGrothendieck.SenOperatorTraceBound.De
