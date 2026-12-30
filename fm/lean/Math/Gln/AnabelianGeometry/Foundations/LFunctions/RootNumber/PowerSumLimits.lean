import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.ProductOfRoots
import Gln.AnabelianGeometry.Foundations.LocalFields.LAdicLogarithm.Main

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Filter Topology

theorem padicAlgCl_norm_inv_sub_one_lt (l : ℕ) [Fact l.Prime] {x : PadicAlgCl l} (hx : ‖x - 1‖ < 1) :
    ‖x⁻¹ - 1‖ < 1 := by
  have hx1 := padicAlgCl_norm_eq_one_of_norm_sub_one_lt₂ l hx
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (by rw [hx1]; exact one_ne_zero)
  have : x⁻¹ - 1 = -(x - 1) / x := by field_simp; ring
  rw [this, norm_div, norm_neg, hx1, div_one]
  exact hx

theorem padicAlgCl_norm_pow_sub_one_lt (l : ℕ) [Fact l.Prime] {x : PadicAlgCl l} (hx : ‖x - 1‖ < 1) (i : ℕ) :
    ‖x ^ i - 1‖ < 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ]; exact padicAlgCl_norm_mul_sub_one_lt l ih hx

theorem tendsto_padicLogApproxSeq_pow (hA : PadicLogLimitAdditive) (l : ℕ) [Fact l.Prime] {x v : PadicAlgCl l} (hx : ‖x - 1‖ < 1)
    (h : Tendsto (padicLogApproxSeq l x) atTop (𝓝 v)) (i : ℕ) :
    Tendsto (padicLogApproxSeq l (x ^ i)) atTop (𝓝 ((i : PadicAlgCl l) * v)) := by
  induction i with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact tendsto_const_nhds.congr fun n => by simp [padicLogApproxSeq]
  | succ i ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact hA l _ _ _ _ (padicAlgCl_norm_pow_sub_one_lt l hx i) hx ih h

theorem lim_rel (hA : PadicLogLimitAdditive) (hR : PadicLogLimitRootOfUnity) (l : ℕ) [Fact l.Prime]
    (P Q P0 Q0 ε : PadicAlgCl l) (i : ℕ) (vP vQ vP0 vQ0 : PadicAlgCl l)
    (hP : ‖P - 1‖ < 1) (hQ : ‖Q - 1‖ < 1) (hP0 : ‖P0 - 1‖ < 1) (hQ0 : ‖Q0 - 1‖ < 1)
    (lP : Tendsto (padicLogApproxSeq l P) atTop (𝓝 vP)) (lQ : Tendsto (padicLogApproxSeq l Q) atTop (𝓝 vQ))
    (lP0 : Tendsto (padicLogApproxSeq l P0) atTop (𝓝 vP0)) (lQ0 : Tendsto (padicLogApproxSeq l Q0) atTop (𝓝 vQ0))
    (ζ ζ0 : PadicAlgCl l) (k k0 : ℕ) (hk : 0 < k) (hk0 : 0 < k0) (hζ : ζ ^ k = 1) (hζ0 : ζ0 ^ k0 = 1)
    (eP : P = ζ * Q * ε ^ i) (eP0 : P0 = ζ0 * Q0 * ε) :
    vP - vQ = (i : PadicAlgCl l) * (vP0 - vQ0) := by
  have hQn := padicAlgCl_norm_eq_one_of_norm_sub_one_lt₂ l hQ
  have hP0n := padicAlgCl_norm_eq_one_of_norm_sub_one_lt₂ l hP0
  have hQ00 : Q ≠ 0 := norm_ne_zero_iff.1 (by rw [hQn]; exact one_ne_zero)
  have hP00 : P0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hP0n]; exact one_ne_zero)
  set w := P * Q0 ^ i * (Q * P0 ^ i)⁻¹ with hw
  have hwn : ‖w - 1‖ < 1 := padicAlgCl_norm_mul_sub_one_lt l (padicAlgCl_norm_mul_sub_one_lt l hP (padicAlgCl_norm_pow_sub_one_lt l hQ0 i))
    (padicAlgCl_norm_inv_sub_one_lt l (padicAlgCl_norm_mul_sub_one_lt l hQ (padicAlgCl_norm_pow_sub_one_lt l hP0 i)))
  have hζ0n : ζ0 ≠ 0 := by
    rintro rfl; rw [zero_pow hk0.ne'] at hζ0; exact zero_ne_one hζ0
  have hQ0n : Q0 ≠ 0 := by
    have := padicAlgCl_norm_eq_one_of_norm_sub_one_lt₂ l hQ0
    exact norm_ne_zero_iff.1 (by rw [this]; exact one_ne_zero)
  have hε : ε ≠ 0 := by
    rintro rfl; rw [eP0, mul_zero] at hP00; exact hP00 rfl
  have hwe : w = ζ * (ζ0 ^ i)⁻¹ := by
    rw [hw, eP, eP0]
    field_simp
    ring
  have hwk : w ^ (k * k0) = 1 := by
    have a1 : ζ ^ (k * k0) = 1 := by rw [pow_mul, hζ, one_pow]
    have a2 : ζ0 ^ (i * (k * k0)) = 1 := by
      rw [show i * (k * k0) = k0 * (k * i) by ring, pow_mul, hζ0, one_pow]
    rw [hwe, mul_pow, inv_pow, ← pow_mul, a1, a2]
    simp
  have lw : Tendsto (padicLogApproxSeq l w) atTop (𝓝 0) := hR l w (k * k0) (Nat.mul_pos hk hk0) hwk hwn
  have l1 := hA l _ _ _ _ hP (padicAlgCl_norm_pow_sub_one_lt l hQ0 i) lP (tendsto_padicLogApproxSeq_pow hA l hQ0 lQ0 i)
  have l2 := hA l _ _ _ _ hwn (padicAlgCl_norm_mul_sub_one_lt l hQ (padicAlgCl_norm_pow_sub_one_lt l hP0 i)) lw
    (hA l _ _ _ _ hQ (padicAlgCl_norm_pow_sub_one_lt l hP0 i) lQ (tendsto_padicLogApproxSeq_pow hA l hP0 lP0 i))
  have hwq : w * (Q * P0 ^ i) = P * Q0 ^ i := by
    rw [hw, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hQ00 (pow_ne_zero _ hP00)), mul_one]
  rw [hwq] at l2
  have := tendsto_nhds_unique l1 l2
  linear_combination this

end FunctionFieldLFunctionRoots
end G
end PadicSections
