import Gln.GaussianModel.QuaternionForms.Cone.WeightTwoForms.CubicPointCount
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

noncomputable section
namespace FiniteCoverTheory.LemniscatePointCount
open Finset
open QuaternionForms (frobTrace)
variable {q : ℕ} [hq : Fact q.Prime] {R : Type} [CommRing R] [IsDomain R] [CharZero R] {ω : R}

def curve : WeierstrassCurve ℤ := ⟨0, 0, 0, -1, 0⟩

theorem curve_ne : curve.Δ ≠ 0 := by decide

omit [CharZero R] in
theorem sq_eq (w : IsPrimitiveRoot ω 4) : ω ^ 2 = -1 := (w.pow (a := 2) (b := 2) (by simp) rfl).eq_neg_one_of_two_right

theorem card_sqrt (h : q ≠ 2) (a : ZMod q) : (#{x | x ^ 2 = a} : ℤ) = quadraticChar _ a + 1 := by
  simpa using quadraticChar_card_sqrts (by rwa [ZMod.ringChar_zmod_n]) a

theorem trace_count : frobTrace curve q = q - ∑ x : ZMod q, #{y | y ^ 2 = x ^ 3 - x} := by
  rw [frobTrace, Nat.card_congr (Equiv.subtypeEquivRight (q := fun P : ZMod q × ZMod q => P.2 ^ 2 = P.1 ^ 3 - P.1) fun P => by
    simp [WeierstrassCurve.Affine.equation_iff, curve, sub_eq_add_neg]), Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [card_filter, Fintype.sum_prod_type]

theorem trace_eq (h : q ≠ 2) : frobTrace curve q = -∑ x : ZMod q, quadraticChar _ (x ^ 3 - x) := by
  simp [trace_count, card_sqrt h, sum_add_distrib, -quadraticChar_apply]

theorem trace_inert (h : q % 4 = 3) : frobTrace curve q = 0 := by
  have n : q ≠ 2 := by omega
  have m : quadraticChar (ZMod q) (-1) = -1 := by
    rw [quadraticChar_neg_one (by rwa [ZMod.ringChar_zmod_n]), ZMod.card, ZMod.χ₄_nat_three_mod_four h]
  have := Equiv.sum_comp (.neg _) fun x : ZMod q => quadraticChar _ (x ^ 3 - x)
  simp only [Equiv.neg_apply, fun x : ZMod q => show (-x) ^ 3 - -x = -1 * (x ^ 3 - x) by ring, map_mul, m, ← mul_sum] at this
  rw [trace_eq n]; omega

omit [CharZero R] in
theorem primary_jacobi (w : IsPrimitiveRoot ω 4) (h : q % 4 = 1) {χ ρ : MulChar (ZMod q) R} (c : χ ^ 4 = 1) (n : χ ≠ 1) (r : ρ ^ 2 = 1) (m : ρ ≠ 1) :
    2 + 2 * ω ∣ -jacobiSum χ ρ - 1 := by
  have d : 2 + 2 * ω ∣ ∑ t, (χ t - 1) * (ρ (1 - t) - 1) := dvd_sum fun t _ => by
    obtain rfl | a := eq_or_ne t 0
    · simp
    obtain rfl | b := eq_or_ne 1 t
    · simp
    obtain ⟨k, -, e⟩ := MulChar.exists_apply_eq_pow c w a
    obtain f | f := sq_eq_one_iff.1 (show ρ (1 - t) ^ 2 = 1 by rw [← ρ.pow_apply' (by simp), r, MulChar.one_apply (sub_ne_zero.2 b).isUnit])
    · simp [f]
    obtain ⟨z, g⟩ := sub_one_dvd_pow_sub_one ω k
    exact ⟨-ω * z, by rw [e, f, g]; linear_combination 2 * z * sq_eq w⟩
  have s := ((Equiv.subLeft 1).sum_comp ρ).trans (MulChar.sum_eq_zero_of_ne_one m)
  simp only [Equiv.subLeft_apply] at s
  simp only [sub_mul, mul_sub, sum_sub_distrib, one_mul, mul_one, s, MulChar.sum_eq_zero_of_ne_one n, sum_const, card_univ, ZMod.card, nsmul_one] at d
  obtain ⟨z, d⟩ := d
  have e : (q : R) = (4 * (q / 4) + 1 : ℕ) := congrArg _ (by omega)
  push_cast at e
  exact ⟨(1 - ω) * (q / 4 : ℕ) - z, by rw [jacobiSum]; linear_combination -d + e + 2 * ((q / 4 : ℕ) : R) * sq_eq w⟩

theorem trace_split (w : IsPrimitiveRoot ω 4) (h : q % 4 = 1) :
    ∃ a b : R, 2 + 2 * ω ∣ a - 1 ∧ 2 + 2 * ω ∣ b - 1 ∧ a * b = q ∧ a + b = frobTrace curve q := by
  have odd : q ≠ 2 := by omega
  obtain ⟨χ, o⟩ := MulChar.exists_mulChar_orderOf (ZMod q) (by rw [ZMod.card]; omega) w
  have four : χ ^ 4 = 1 := o ▸ pow_orderOf_eq_one χ
  have two : (χ ^ 2) ^ 2 = 1 := by rwa [← pow_mul]
  have ne (k) (n : ¬4 ∣ k) : χ ^ k ≠ 1 := fun e => n (o ▸ orderOf_dvd_of_pow_eq_one e)
  have one : χ ≠ 1 := pow_one χ ▸ ne 1 (by omega)
  have inv : χ⁻¹ = χ ^ 2 * χ := inv_eq_of_mul_eq_one_left four
  have quad (a) : (quadraticChar _ a : R) = (χ ^ 2) a := by
    obtain ⟨g, gen⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
    have neg {ρ : MulChar (ZMod q) R} (r : ρ ^ 2 = 1) (n : ρ ≠ 1) : ρ g = -1 :=
      (sq_eq_one_iff.1 (by rw [← ρ.pow_apply_coe, r, MulChar.one_apply_coe])).resolve_left fun e => n ((MulChar.eq_iff gen ..).2 (by simpa))
    refine DFunLike.congr_fun ((MulChar.eq_iff gen ((quadraticChar _).ringHomComp (Int.castRingHom R)) _).2 ?_) a
    rw [neg two (ne 2 (by omega)), neg ((quadraticChar_isQuadratic _).comp _).sq_eq_one
      ((MulChar.ringHomComp_ne_one_iff (RingHom.injective_int _)).2 (quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n])))]
  refine ⟨_, _, primary_jacobi w h four one two (ne 2 (by omega)), primary_jacobi (χ := χ⁻¹) w h (by simp [four]) (by simpa) two (ne 2 (by omega)), ?_, ?_⟩
  · have i := IsFractionRing.injective R (FractionRing R)
    have n {φ} := (MulChar.ringHomComp_ne_one_iff (R := ZMod q) i (χ := φ)).2
    apply i
    nth_rw 2 [← inv_eq_of_mul_eq_one_left ((sq (χ ^ 2)).symm.trans two)]
    rw [neg_mul_neg, map_mul, ← jacobiSum_ringHomComp, ← jacobiSum_ringHomComp, ← MulChar.ringHomComp_inv, ← MulChar.ringHomComp_inv,
      jacobiSum_mul_jacobiSum_inv _ (n one) (n (ne 2 (by omega)))]
    · simp
    · rw [← MulChar.ringHomComp_mul, ← pow_succ']; exact n (ne 3 (by omega))
    · simp [ZMod.ringChar_zmod_n]; omega
  have e (x : ZMod q) : (χ ^ 2) (x ^ 3 - x) = χ (x ^ 2) * (χ ^ 2) (1 - x ^ 2) := by
    simp only [sq χ, χ.mul_apply, ← map_mul]; congr 1; ring
  simp only [trace_eq odd, Int.cast_neg, Int.cast_sum, quad, e]
  rw [← sum_fiberwise' univ (· ^ 2) fun t => χ t * (χ ^ 2) (1 - t), ← neg_add, jacobiSum, jacobiSum, ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun t _ => ?_)
  rw [sum_const, ← natCast_zsmul, card_sqrt odd, zsmul_eq_mul, Int.cast_add, quad, inv, MulChar.mul_apply]; push_cast; ring

end FiniteCoverTheory.LemniscatePointCount
