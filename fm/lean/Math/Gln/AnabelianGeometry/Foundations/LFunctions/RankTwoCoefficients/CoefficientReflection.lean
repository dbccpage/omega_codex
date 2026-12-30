import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.DivisorFunction

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open PowerSeries

def prodOneSubCoeffInt {F : Type} [Field F] (A : Multiset F) (z : ℤ) : F :=
  if z < 0 then 0 else coeff z.toNat ((A.map fun a => 1 - C a * X).prod)

theorem prodOneSubCoeffInt_zero {F : Type} [Field F] (z : ℤ) :
    prodOneSubCoeffInt (0 : Multiset F) z = if z = 0 then 1 else 0 := by
  unfold prodOneSubCoeffInt
  by_cases hz : z < 0
  · rw [if_pos hz, if_neg (by omega)]
  · rw [if_neg hz]
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ z)
    simp [coeff_one]

theorem prodOneSubCoeffInt_cons {F : Type} [Field F] (a : F) (B : Multiset F) (z : ℤ) :
    prodOneSubCoeffInt (a ::ₘ B) z = prodOneSubCoeffInt B z - a * prodOneSubCoeffInt B (z - 1) := by
  unfold prodOneSubCoeffInt
  rw [Multiset.map_cons, Multiset.prod_cons]
  by_cases hz : z < 0
  · rw [if_pos hz, if_pos hz, if_pos (by omega)]; ring
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ z)
    rcases k with _ | k
    · simp [sub_mul]
    · rw [if_neg hz, if_neg hz, if_neg (by omega)]
      have e1 : (((k + 1 : ℕ) : ℤ)).toNat = k + 1 := by simp
      have e2 : (((k + 1 : ℕ) : ℤ) - 1).toNat = k := by omega
      rw [e1, e2, sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul]

theorem prodOneSubCoeffInt_high {F : Type} [Field F] :
    ∀ A : Multiset F, ∀ z : ℤ, (A.card : ℤ) < z → prodOneSubCoeffInt A z = 0 := by
  intro A
  induction A using Multiset.induction_on with
  | empty => intro z hz; rw [prodOneSubCoeffInt_zero, if_neg (by simp at hz; omega)]
  | cons a B ih =>
    intro z hz
    rw [Multiset.card_cons] at hz
    rw [prodOneSubCoeffInt_cons, ih z (by push_cast at hz; omega), ih (z - 1) (by push_cast at hz; omega)]
    ring

theorem prodOneSubCoeffInt_map_div_reflect {F : Type} [Field F] (q : F) (hq : q ≠ 0) :
    ∀ A : Multiset F, (∀ a ∈ A, a ≠ 0) → ∀ z : ℤ,
      prodOneSubCoeffInt (A.map fun a => q / a) ((A.card : ℤ) - z) * A.prod =
        (-1) ^ A.card * q ^ ((A.card : ℤ) - z) * prodOneSubCoeffInt A z := by
  intro A
  induction A using Multiset.induction_on with
  | empty =>
    intro _ z
    simp only [Multiset.map_zero, Multiset.card_zero, Multiset.prod_zero, prodOneSubCoeffInt_zero,
      pow_zero, one_mul, mul_one, Nat.cast_zero, zero_sub]
    by_cases hz : z = 0
    · subst hz; simp
    · rw [if_neg (by omega), if_neg hz, mul_zero]
  | cons a B ih =>
    intro hA z
    have ha : a ≠ 0 := hA a (Multiset.mem_cons_self a B)
    have hB : ∀ b ∈ B, b ≠ 0 := fun b hb => hA b (Multiset.mem_cons_of_mem hb)
    have i1 := ih hB (z - 1)
    have i2 := ih hB z
    rw [Multiset.map_cons, Multiset.card_cons, Multiset.prod_cons, prodOneSubCoeffInt_cons,
      prodOneSubCoeffInt_cons]
    push_cast
    have e1 : (B.card : ℤ) + 1 - z = B.card - (z - 1) := by ring
    have e2 : (B.card : ℤ) - (z - 1) - 1 = B.card - z := by ring
    rw [e1, e2]
    have hz1 : q ^ ((B.card : ℤ) - (z - 1)) = q * q ^ ((B.card : ℤ) - z) := by
      rw [show (B.card : ℤ) - (z - 1) = 1 + (B.card - z) by ring, zpow_add₀ hq, zpow_one]
    rw [hz1] at i1
    rw [hz1]
    calc _
        = a * (prodOneSubCoeffInt (Multiset.map (fun a => q / a) B) (↑B.card - (z - 1)) * B.prod) -
          q * (a / a) * (prodOneSubCoeffInt (Multiset.map (fun a => q / a) B) (↑B.card - z) * B.prod) := by
            ring
      _ = _ := by
            rw [i1, i2, div_self ha, pow_succ]
            ring

end FunctionFieldLFunctionRoots
end G
end PadicSections
