import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime]

theorem teichmullerMap_ne_zero₂ {k : Type} [Field k] (om : TeichmullerMapData k p) {x : AlgebraicClosure k} (hx : x ≠ 0) :
    om.om x ≠ 0 := by
  obtain ⟨n, hn, h1⟩ := om.root x hx
  intro h0
  rw [h0] at h1
  have : p ^ n - 1 ≠ 0 := by
    have := Nat.one_lt_pow (by omega : n ≠ 0) (Fact.out : p.Prime).one_lt
    omega
  rw [zero_pow this] at h1
  exact zero_ne_one h1

theorem teichmullerLift_map_one {k : Type} [Field k] (om : TeichmullerMapData k p) : om.om 1 = 1 := by
  have h := om.mul 1 1
  rw [mul_one] at h
  have h0 := teichmullerMap_ne_zero₂ om (one_ne_zero (α := AlgebraicClosure k))
  have : om.om 1 * 1 = om.om 1 * om.om 1 := by rw [mul_one]; exact h
  exact (mul_left_cancel₀ h0 this).symm

theorem teichmullerMap_pow₃ {k : Type} [Field k] (om : TeichmullerMapData k p) (x : AlgebraicClosure k) (n : ℕ) :
    om.om (x ^ n) = om.om x ^ n := by
  induction n with
  | zero => simp [teichmullerLift_map_one]
  | succ n ih => rw [pow_succ, om.mul, ih, pow_succ]

variable {K : Type} [Field K]

abbrev TeichmullerOfParam (X : Src K) (om : TeichmullerMapData X.k p) : PadicAlgCl p :=
  om.om (algebraMap X.k (AlgebraicClosure X.k) X.c)

theorem teichmullerOfParam_pow_eq_and_ne (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) :
    3 ≤ qq X ∧ TeichmullerOfParam X om ^ qq X = TeichmullerOfParam X om ∧ TeichmullerOfParam X om ≠ 0 ∧ TeichmullerOfParam X om ≠ 1 ∧
      TeichmullerOfParam X om ^ (qq X - 1) = 1 := by
  obtain ⟨hfin, hchar, _, hc0, hc1, _⟩ := hX
  letI : Fintype X.k := Fintype.ofFinite X.k
  have hq : qq X = Fintype.card X.k := Nat.card_eq_fintype_card
  have h3 : 3 ≤ qq X := by
    rw [hq]
    have hinj : Function.Injective (![0, 1, X.c] : Fin 3 → X.k) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    simpa using Fintype.card_le_of_injective _ hinj
  have hinj := (algebraMap X.k (AlgebraicClosure X.k)).injective
  have hzq : TeichmullerOfParam X om ^ qq X = TeichmullerOfParam X om := by
    unfold TeichmullerOfParam
    rw [← teichmullerMap_pow₃, ← map_pow, hq, FiniteField.pow_card]
  have hz0 : TeichmullerOfParam X om ≠ 0 := teichmullerMap_ne_zero₂ om (by
    intro h; apply hc0; apply hinj; rw [h, map_zero])
  have hz1 : TeichmullerOfParam X om ≠ 1 := by
    intro h
    apply hc1
    apply hinj
    rw [map_one]
    apply om.sep
    unfold TeichmullerOfParam at h
    rw [h, teichmullerLift_map_one, sub_self, norm_zero]
    exact one_pos
  refine ⟨h3, hzq, hz0, hz1, ?_⟩
  have : TeichmullerOfParam X om ^ (qq X - 1) * TeichmullerOfParam X om = 1 * TeichmullerOfParam X om := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), hzq, one_mul]
  exact mul_right_cancel₀ hz0 this

theorem norm_coe_baseWittRing_le_one (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) (x : W0 X om) :
    ‖(x : PadicAlgCl p)‖ ≤ 1 := by
  obtain ⟨_, _, _, _, hz1⟩ := teichmullerOfParam_pow_eq_and_ne X hX om
  have h3 := (teichmullerOfParam_pow_eq_and_ne X hX om).1
  have hz : ‖TeichmullerOfParam X om‖ = 1 := by
    have h := congrArg norm hz1
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h
  obtain ⟨x, hx⟩ := x
  show ‖x‖ ≤ 1
  unfold W0 at hx
  induction hx using Subring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨z, _, rfl⟩ | hy
    · rw [PadicAlgCl.norm_extends]
      exact PadicInt.norm_le_one z
    · rw [Set.mem_singleton_iff] at hy
      rw [hy]; exact hz.le
  | zero => simp
  | one => simp
  | add a b _ _ ha hb => exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  | neg a _ ha => rwa [norm_neg]
  | mul a b _ _ ha hb => rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb

theorem not_isUnit_prime_baseWittRing (X : Src K) (hX : SrcAx p X) (om : TeichmullerMapData X.k p) :
    ¬ IsUnit (p : W0 X om) := by
  rintro ⟨u, hu⟩
  have h1 : ((u : W0 X om) : PadicAlgCl p) * ((↑u⁻¹ : W0 X om) : PadicAlgCl p) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
  rw [hu] at h1
  have hp : ((p : W0 X om) : PadicAlgCl p) = ((p : ℚ_[p]) : PadicAlgCl p) := by
    simp [map_natCast]
  have hn := congrArg norm h1
  rw [norm_mul, hp, PadicAlgCl.norm_extends, Padic.norm_p, norm_one] at hn
  have hb := norm_coe_baseWittRing_le_one X hX om (↑u⁻¹)
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have : (p : ℝ)⁻¹ * ‖((↑u⁻¹ : W0 X om) : PadicAlgCl p)‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hb) hp1
  linarith

end Hzk
end G
end PadicSections
