import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.MonomialReduction
import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.CommonDenominator

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial

variable (X : FrobeniusLevelData)

theorem frobeniusLevelData_one_lt_q (hX : X.IsFrobeniusLevelData) : 1 < X.q := by
  have := finite_of_isFrobeniusLevelData X hX
  have : Fintype X.k := Fintype.ofFinite _
  rw [q, Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

theorem one_le_exponent_of_good (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (hG : X.Good n0 x0) : 1 ≤ n0 := by
  have h1 : X.q ^ X.κ ∣ X.q ^ n0 := dvd_of_mul_left_dvd hG.2.1
  have h2 := (Nat.pow_dvd_pow_iff_le_right (frobeniusLevelData_one_lt_q X hX)).mp h1
  have := one_le_level_of_isFrobeniusLevelData X hX
  omega

theorem red_twistUnitRoot_ne_zero (x0 : Fin X.t → ℕ) : X.red (X.TwistUnitRoot x0) ≠ 0 := by
  rw [TwistUnitRoot, map_prod]
  rw [Finset.prod_ne_zero_iff]
  intro j _
  rw [map_pow]
  exact pow_ne_zero _ (hb_ne_zero X j)

theorem galois_hpow_div_eq_galois_twistUnitRoot_div (hX : X.IsFrobeniusLevelData) (x0 : Fin X.t → ℕ) (de : X.LevelGaloisGroup) :
    de (X.hpow x0) / X.hpow x0 = de (X.red (X.TwistUnitRoot x0)) / X.red (X.TwistUnitRoot x0) := by
  rw [hpow_eq_red_root_mul, map_mul, map_pow, galois_fixes_hb_index X hX]
  have := pow_ne_zero (x0 X.ist) (hb_ne_zero X X.ist)
  field_simp

theorem act_twistUnit_of_mem (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (hG : X.Good n0 x0)
    (de : X.LevelGaloisGroup) (hde : de ∈ X.DeP) : X.act de (X.TwistUnit x0) = X.TwistUnit x0 := by
  apply act_twistUnit_eq_of_red_twistUnitRoot_fixed X hX
  rw [(act_fixes_coordinate_and_commutes X hX de).2.2]
  have h1 := hG.2.2.1 de hde
  have h2 := galois_hpow_div_eq_galois_twistUnitRoot_div X hX x0 de
  have h3 : X.hpow x0 ≠ 0 := by
    rw [hpow_eq_red_root_mul]
    exact mul_ne_zero (red_twistUnitRoot_ne_zero X x0) (pow_ne_zero _ (hb_ne_zero X X.ist))
  rw [h1, div_self h3] at h2
  have h4 := red_twistUnitRoot_ne_zero X x0
  field_simp at h2
  exact h2.symm

theorem galois_ratio_ne_pow_of_not_mem (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (hG : X.Good n0 x0)
    (de : X.LevelGaloisGroup) (hde : de ∉ X.DeP) (w : X.K) :
    de (X.red (X.TwistUnit x0)) / X.red (X.TwistUnit x0) ≠ w ^ (X.q ^ n0 - 1) := by
  intro hw
  have hn0 := one_le_exponent_of_good X hX n0 x0 hG
  set ρ := de (X.hpow x0) / X.hpow x0 with hρ
  have hh : X.hpow x0 ≠ 0 := by
    rw [hpow_eq_red_root_mul]
    exact mul_ne_zero (red_twistUnitRoot_ne_zero X x0) (pow_ne_zero _ (hb_ne_zero X X.ist))
  have hρ0 : ρ ≠ 0 := div_ne_zero ((map_ne_zero_iff de de.injective).mpr hh) hh
  set Q := X.q ^ (X.κ - 1)
  set R1 := X.q ^ n0 - 1
  have hQ : ρ ^ Q = w ^ R1 := by
    rw [← hw, hρ, galois_hpow_div_eq_galois_twistUnitRoot_div X hX, twistUnit_eq_root_pow, map_pow, map_pow, div_pow]
  have hcop : Nat.Coprime Q R1 := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd X.q R1 ∣ X.q ^ n0 := dvd_trans (Nat.gcd_dvd_left _ _) (dvd_pow_self _ (by omega))
    have hd2 : Nat.gcd X.q R1 ∣ R1 := Nat.gcd_dvd_right _ _
    have hpos : 1 ≤ X.q ^ n0 := Nat.one_le_pow _ _ (by have := frobeniusLevelData_one_lt_q X hX; omega)
    have := Nat.dvd_sub hd1 hd2
    have e : X.q ^ n0 - R1 = 1 := by omega
    rw [e] at this
    exact Nat.dvd_one.mp this
  have hb := Nat.gcd_eq_gcd_ab Q R1
  rw [Nat.Coprime.gcd_eq_one hcop, Nat.cast_one] at hb
  apply hG.2.2.2.1 de hde (w ^ (Nat.gcdA Q R1) * ρ ^ (Nat.gcdB Q R1))
  rw [← hρ]
  calc ρ = ρ ^ (1 : ℤ) := (zpow_one ρ).symm
    _ = ρ ^ ((Q : ℤ) * Nat.gcdA Q R1 + (R1 : ℤ) * Nat.gcdB Q R1) := by rw [← hb]
    _ = (ρ ^ Q) ^ (Nat.gcdA Q R1) * (ρ ^ (Nat.gcdB Q R1)) ^ R1 := by
        rw [zpow_add₀ hρ0, zpow_mul, zpow_natCast, mul_comm (R1 : ℤ), zpow_mul, zpow_natCast]
    _ = (w ^ (Nat.gcdA Q R1) * ρ ^ (Nat.gcdB Q R1)) ^ R1 := by
        have e1 : (w ^ R1 : X.K) ^ (Nat.gcdA Q R1) = (w ^ (Nat.gcdA Q R1)) ^ R1 := by
          rw [← zpow_natCast w R1, ← zpow_natCast (w ^ (Nat.gcdA Q R1)) R1, ← zpow_mul, ← zpow_mul,
            mul_comm]
        rw [hQ, e1, mul_pow]

theorem red_twistUnit_ne_zero (x0 : Fin X.t → ℕ) : X.red (X.TwistUnit x0) ≠ 0 := by
  rw [twistUnit_eq_root_pow, map_pow]
  exact pow_ne_zero _ (red_twistUnitRoot_ne_zero X x0)

theorem mem_scalingGalois_of_act_twistUnit_eq (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (hG : X.Good n0 x0)
    (de : X.LevelGaloisGroup) (h : X.act de (X.TwistUnit x0) = X.TwistUnit x0) : de ∈ X.DeP := by
  by_contra hde
  apply galois_ratio_ne_pow_of_not_mem X hX n0 x0 hG de hde 1
  rw [← (act_fixes_coordinate_and_commutes X hX de).2.2, h, div_self (red_twistUnit_ne_zero X x0), one_pow]

theorem isUnit_algebraMap_act_twistUnit (hX : X.IsFrobeniusLevelData) (x0 : Fin X.t → ℕ) (de : X.LevelGaloisGroup) :
    IsUnit (algebraMap X.A (X.LocalizationAtP hX) (X.act de (X.TwistUnit x0))) :=
  ((twistUnit_unit X x0).map (X.act de)).map (algebraMap X.A (X.LocalizationAtP hX))

theorem twistUnit_conj_ratio_sub_pow_notMem_span_p (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (hG : X.Good n0 x0)
    (de de' : X.LevelGaloisGroup) :
    (isUnit_algebraMap_act_twistUnit X hX x0 de).unit⁻¹ = (isUnit_algebraMap_act_twistUnit X hX x0 de').unit⁻¹ ∨
    ∀ z : X.LocalizationAtP hX, (↑((isUnit_algebraMap_act_twistUnit X hX x0 de).unit⁻¹ : (X.LocalizationAtP hX)ˣ) : X.LocalizationAtP hX) *
      (↑(((isUnit_algebraMap_act_twistUnit X hX x0 de').unit⁻¹)⁻¹ : (X.LocalizationAtP hX)ˣ) : X.LocalizationAtP hX) -
        z ^ (X.q ^ n0 - 1) ∉
      Ideal.span {algebraMap X.Wk (X.LocalizationAtP hX) X.pk} := by
  by_cases hδ : de⁻¹ * de' ∈ X.DeP
  · left
    rw [inv_inj]
    ext
    simp only [IsUnit.unit_spec]
    have := act_twistUnit_of_mem X hX n0 x0 hG _ hδ
    rw [show de' = de * (de⁻¹ * de') by group, map_mul, AlgEquiv.mul_apply, this]
  · right
    intro z hz
    rw [inv_inv] at hz
    set u := (isUnit_algebraMap_act_twistUnit X hX x0 de).unit
    set u' := (isUnit_algebraMap_act_twistUnit X hX x0 de').unit
    have hu : (u : X.LocalizationAtP hX) = algebraMap X.A _ (X.act de (X.TwistUnit x0)) := IsUnit.unit_spec _
    have hu' : (u' : X.LocalizationAtP hX) = algebraMap X.A _ (X.act de' (X.TwistUnit x0)) :=
      IsUnit.unit_spec _
    have hinv : X.LocalizationReduction hX (↑u⁻¹) = (X.LocalizationReduction hX ↑u)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
    rw [mem_span_p_iff_localizationReduction_eq_zero, map_sub, map_mul, hinv, hu, hu', localizationReduction_alg, localizationReduction_alg,
      (act_fixes_coordinate_and_commutes X hX de).2.2, (act_fixes_coordinate_and_commutes X hX de').2.2, sub_eq_zero, map_pow] at hz
    apply galois_ratio_ne_pow_of_not_mem X hX n0 x0 hG _ hδ ((de⁻¹ : X.LevelGaloisGroup) (X.LocalizationReduction hX z))
    rw [← map_pow, ← hz, map_mul, map_inv₀, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply, ← AlgEquiv.mul_apply, div_eq_mul_inv, mul_comm]

end FrobeniusLevelData
end Hzk
end G
end PadicSections
