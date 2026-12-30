import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.ThetaStability
import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.LocalizationActions

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial

variable (X : FrobeniusLevelData)

theorem frobeniusLevelData_p_dvd_q (hX : X.IsFrobeniusLevelData) : X.p ∣ X.q := by
  have := finite_of_isFrobeniusLevelData X hX
  have := charP_of_isFrobeniusLevelData X hX
  have : Fintype X.k := Fintype.ofFinite _
  obtain ⟨n, _, hn⟩ := FiniteField.card X.k X.p
  have hq : X.q = X.p ^ (n : ℕ) := by
    rw [q, Nat.card_eq_fintype_card, hn]
  rw [hq]
  exact dvd_pow_self _ n.ne_zero

theorem exists_p_eq_algebraMap_pk_mul (hX : X.IsFrobeniusLevelData) : ∃ r : X.A, (X.p : X.A) = algebraMap X.Wk X.A X.pk * r := by
  have := charP_of_isFrobeniusLevelData X hX
  have h1 : IsLocalRing.residue X.Wk (X.p : X.Wk) = 0 := by
    rw [map_natCast]
    exact CharP.cast_eq_zero _ _
  rw [IsLocalRing.residue_eq_zero_iff, maximalIdeal_eq_span_of_isFrobeniusLevelData X hX] at h1
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h1
  exact ⟨algebraMap X.Wk X.A r, by rw [← map_natCast (algebraMap X.Wk X.A), ← hr, map_mul, mul_comm]⟩

theorem pow_q_pow_eq_of_sub_mem_pIdeal (hX : X.IsFrobeniusLevelData) (x y : X.A) (h : x - y ∈ X.pA) :
    x ^ (X.q ^ (X.κ - 1)) = y ^ (X.q ^ (X.κ - 1)) := by
  obtain ⟨r, hr⟩ := exists_p_eq_algebraMap_pk_mul X hX
  obtain ⟨e0, he0⟩ := (mem_pIdeal_iff_exists_mul X _).mp h
  set t := algebraMap X.Wk X.A X.pk with ht
  have key : ∀ j, ∃ e, x ^ (X.p ^ j) = y ^ (X.p ^ j) + t ^ (j + 1) * e := by
    intro j
    induction j with
    | zero => exact ⟨e0, by rw [pow_zero, pow_one, pow_one, pow_one, ← he0]; ring⟩
    | succ j ih =>
      obtain ⟨e, he⟩ := ih
      obtain ⟨e', he'⟩ := ExpandPowerDivisibility.exists_add_pow_mul_pow_eq_add_pow_succ_mul X.p t r hr j (y ^ (X.p ^ j)) e
      refine ⟨e', ?_⟩
      rw [pow_succ, pow_mul, pow_mul, he, he']
  obtain ⟨e, he⟩ := key (X.κ - 1)
  have htk : t ^ (X.κ - 1 + 1) = 0 := by
    rw [Nat.sub_add_cancel (one_le_level_of_isFrobeniusLevelData X hX), ht, ← map_pow, pow_level_eq_zero_of_isFrobeniusLevelData X hX, map_zero]
  rw [htk, zero_mul, add_zero] at he
  obtain ⟨m, hm⟩ := pow_dvd_pow_of_dvd (frobeniusLevelData_p_dvd_q X hX) (X.κ - 1)
  rw [hm, pow_mul, pow_mul, he]

def TwistUnitRoot (x0 : Fin X.t → ℕ) : X.A := ∏ j, (X.h j : X.A) ^ (Function.update x0 X.ist 0) j

theorem twistUnit_eq_root_pow (x0 : Fin X.t → ℕ) :
    X.TwistUnit x0 = X.TwistUnitRoot x0 ^ (X.q ^ (X.κ - 1)) := by
  rw [TwistUnit, TwistUnitRoot, ← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [H, ← pow_mul, ← pow_mul, mul_comm]

theorem act_twistUnit_eq_of_red_twistUnitRoot_fixed (hX : X.IsFrobeniusLevelData) (x0 : Fin X.t → ℕ) (de : X.LevelGaloisGroup)
    (h : X.red (X.act de (X.TwistUnitRoot x0)) = X.red (X.TwistUnitRoot x0)) :
    X.act de (X.TwistUnit x0) = X.TwistUnit x0 := by
  rw [twistUnit_eq_root_pow, map_pow]
  apply pow_q_pow_eq_of_sub_mem_pIdeal X hX
  rw [mem_pA_iff_red_eq_zero X hX, map_sub, h, sub_self]

theorem galois_fixes_red_y (hX : X.IsFrobeniusLevelData) (de : X.LevelGaloisGroup) : de (X.red X.Dt.y) = X.red X.Dt.y := by
  have hmem : X.red X.Dt.y ∈ X.K0 := IntermediateField.mem_adjoin_simple_self _ _
  have := de.commutes ⟨X.red X.Dt.y, hmem⟩
  exact this

theorem galois_fixes_hb_index (hX : X.IsFrobeniusLevelData) (de : X.LevelGaloisGroup) : de (X.hb X.ist) = X.hb X.ist := by
  rw [hb, h_index_coe_eq_y_pow X hX, map_pow, map_pow, galois_fixes_red_y X hX]

theorem hpow_eq_red_root_mul (x0 : Fin X.t → ℕ) :
    X.hpow x0 = X.red (X.TwistUnitRoot x0) * X.hb X.ist ^ (x0 X.ist) := by
  classical
  rw [hpow, TwistUnitRoot, map_prod]
  have e : ∀ j, X.hb j ^ x0 j =
      X.red (X.h j : X.A) ^ (Function.update x0 X.ist 0) j *
        (if j = X.ist then X.hb X.ist ^ x0 X.ist else 1) := by
    intro j
    by_cases hj : j = X.ist
    · subst hj
      simp [hb]
    · simp [Function.update_of_ne hj, hj, hb]
  rw [Finset.prod_congr rfl (fun j _ => e j), Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp [map_pow]

end FrobeniusLevelData
end Hzk
end G
end PadicSections
