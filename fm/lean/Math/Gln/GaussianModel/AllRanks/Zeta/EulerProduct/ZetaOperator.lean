import Gln.GaussianModel.AllRanks.Zeta.EulerProductHypotheses

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Jacquet
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsRapid IsBruhat hat power norm_power continuous_power)
variable {E : Type} [Field E] [NumberField E]
variable {n a b : ℕ} {F : Mat n n E → ℂ} {f : GA n E → ℂ} {z : ℂ}

theorem tilde_slide (Φ : Mat a b E → ℂ) (g : GA a E) (h : GA b E) (ξ : Mat a b E) :
    tilde (fun X : Mat a b E => Φ (g.1 * X * h.1)) ξ = power (-b) g * power (-a) h * tilde Φ ((dual g).1 * ξ * (dual h).1) := by
  refine (Edge.hat_slide g⁻¹ h ξᵀ).trans (congrArg₂ _ ?_ (congrArg _ ?_))
  · simp [power, ← Complex.exp_add, add_comm]
  · simp only [transpose_mul, coe_dual, transpose_transpose, Matrix.mul_assoc]

theorem tilde_left (Φ : Mat a b E → ℂ) (g : GA a E) (ξ : Mat a b E) :
    tilde (fun X : Mat a b E => Φ (g.1 * X)) ξ = power (-b) g * tilde Φ ((dual g).1 * ξ) := by
  simpa only [map_one, Units.val_one, Matrix.mul_one, power_one, mul_one] using tilde_slide Φ g 1 ξ

theorem bruhat_left {Φ : Mat a b E → ℂ} (h : IsBruhat Φ) (g : GA a E) : IsBruhat fun X : Mat a b E => Φ (g.1 * X) := by
  simpa only [Units.val_one, Matrix.mul_one] using h.slide g 1

theorem zeta_const_mul (c : ℂ) : zeta (fun X => c * F X) f z = c * zeta F f z := by
  have (X : Mat n n E) : tilde (fun X => c * F X) X = c * tilde F X := transform_const_mul ..
  simp only [zeta, ← integral_const_mul, kernel, mirror, this]
  exact congrArg _ (funext fun x => by split_ifs <;> ring)

@[fun_prop] theorem differentiable_power (g : GA n E) : Differentiable ℂ (power · g) := by unfold power; fun_prop

variable (two : 2 ≤ n) (h : IsBruhat F) (c : IsCusp f)
include two h c

theorem op_eq (l : n < z.re) (g) : op F z f g = ∫ x, power z x * F x.1 * f (g * x) ∂.haar := by
  have : NeZero n := .of_gt two
  have i := integrable_power h.rapid l
  have j := integrable_kernel h z
  let η (u : ℝ) := if u ≤ 0 then 0 else Complex.exp (-z * u)
  have m : Measurable η := .ite measurableSet_Iic measurable_const (by fun_prop)
  have e (x : GA n E) : η (-detPos g + detPos x) * (F (g⁻¹.1 * x.1) - mirror (fun X => F (g⁻¹.1 * X)) x) =
      power z (g⁻¹ * x) * F (g⁻¹ * x).1 - power z (g⁻¹ * x) * kernel F (g⁻¹ * x) := by
    rw [← detPos_inv, ← detPos_mul]
    simp only [η, kernel, mirror, tilde_left, power_mul (-n), map_mul, Units.val_mul]
    unfold power; split_ifs <;> ring
  have := reflect two (bruhat_left h g⁻¹) c (m.fun_comp (measurable_const_add (-detPos g)))
  simp only [e] at this
  refine (sub_eq_zero.1 ((integral_sub (c.integrable i (measurable_const_mul g)) (c.integrable j (measurable_const_mul g))).symm.trans ?_)).symm
  rw [← this ((i.sub j).comp_mul_left g⁻¹), ← integral_mul_left_eq_self _ g⁻¹]
  exact congrArg _ (funext fun x => by rw [mul_inv_cancel_left, sub_mul])

theorem op_eq_zeta (z g) : op F z f g = power (-z) g * zeta (fun X => F (g⁻¹.1 * X)) f z := by
  have : NeZero n := .of_gt two
  refine congrFun (eq_of_large (σ := n) (differentiable_op h c g)
    (((differentiable_power g).fun_comp differentiable_neg).fun_mul (differentiable_zeta (bruhat_left h g⁻¹) c.1 c.2)) fun z l => ?_) z
  rw [op_eq two h c l, zeta_eq two (bruhat_left h _) c l, ← integral_const_mul, ← integral_mul_left_eq_self _ g⁻¹]
  exact congrArg _ (funext fun x => by rw [mul_inv_cancel_left, power_mul, power_inv, Units.val_mul]; ring)

theorem op_left (k : GA n E) (z g) : op (fun X => F (k.1 * X)) z f g = power (-z) k * op F z f (g * k⁻¹) := by
  rw [op_eq_zeta two (bruhat_left h k) c, op_eq_zeta two h c, ← mul_assoc, mul_comm (power _ k), ← power_mul, inv_mul_cancel_right, _root_.mul_inv_rev, inv_inv]
  simp only [Units.val_mul, mul_assoc]

theorem op_dual (z g) : op F z f g = op (tilde F) (n - z) (fun g => f (dual g)) (dual g) := by
  rw [op_eq_zeta two h c, op_eq_zeta two (bruhat_tilde h) c.dual, zeta_dual two (bruhat_left h _) c, funext (tilde_left F g⁻¹), zeta_const_mul, map_inv,
    ← mul_assoc, power_inv, power_dual, ← power_add]
  congr 2; ring

end Grand.Jacquet
