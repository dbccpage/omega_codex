import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.QuasiPeriodicity

noncomputable section

open Classical

namespace PadicSections.G.ScaledTranslateSquare

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.SingleLevelData PadicSections.G.ValuesInBaseField PadicSections.G.IteratedTranslation PadicSections.G.ThetaQuasiPeriodicity

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem psi_sq {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (hS0a : S0a) (ν E : ℕ) (hν : 2 ≤ ν) (A : T.M) (hA : T.IsFixedOverSubfield (k0 K k Ω) A) (f : T.M → Ω)
    (hf : f ∈ T.Sec (k0 K k Ω) ν A) (b : T.M) (hEb : E • b ∈ T.Λ) (κ : Ω)
    (hPK : (fun g : T.M → Ω => κ • T.Tr (E * ν) b g)^[E] (fun Y => f Y ^ E) = fun Y => f Y ^ E)
    (c : T.M) :
    (κ * T.Tr (E * ν) b (fun Y => f Y ^ E) c) ^ (2 * E) * f (c + (E + 1) • b) ^ (4 * E + 2) =
      f (c + b) ^ ((2 * E + 1) * (E + 1)) * f (c + (2 * E + 1) • b) ^ (E + 1) := by
  have hw : (E * ν) • b = ν • (E • b) := by rw [mul_comm, mul_smul]
  have hwΛ : (E * ν) • b ∈ T.Λ := by rw [hw]; exact T.Λ.nsmul_mem hEb ν
  have e1 : c + (E + 1) • b = c + b + E • b := by rw [add_nsmul, one_nsmul]; abel
  have e2 : c + (2 * E + 1) • b = c + b + E • b + E • b := by
    rw [add_nsmul, one_nsmul, two_mul, add_nsmul]; abel
  have s1 := sec_shift hp hU T hT hS0a ν hν A hA f hf (c + b) (E • b) hEb
  have s2 := sec_shift hp hU T hT hS0a ν hν A hA f hf (c + b + E • b) (E • b) hEb
  rw [thetaCharacter_add_right T _ hEb] at s2
  have hbb : T.χx (E • b) b ^ E = T.χx (E • b) (E • b) := (thetaCharacter_nsmul_right₂ T _ hEb E b).symm
  have hPKc := congrFun hPK (c + b)
  rw [iter_smul] at hPKc
  simp only [Pi.smul_apply, smul_eq_mul] at hPKc
  rw [iter_tr] at hPKc
  have hprod : ∏ i ∈ Finset.range E, T.χx ((E * ν) • b) (c + b + i • b) =
      T.χx ((E * ν) • b) c ^ E * T.χx ((E * ν) • b) b ^ (∑ i ∈ Finset.range (E + 1), i) := by
    have hi : ∀ i : ℕ, T.χx ((E * ν) • b) (c + b + i • b) =
        T.χx ((E * ν) • b) c * T.χx ((E * ν) • b) b ^ (i + 1) := by
      intro i
      have eb : b + i • b = (i + 1) • b := by rw [add_nsmul, one_nsmul, add_comm]
      rw [add_assoc, eb, thetaCharacter_add_right T _ hwΛ, thetaCharacter_nsmul_right₂ T _ hwΛ]
    rw [Finset.prod_congr rfl (fun i _ => hi i), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, Finset.prod_pow_eq_pow_sum, Finset.sum_range_succ' (fun i => i)]
    simp
  rw [hprod] at hPKc
  have hS := Finset.sum_range_id_mul_two (E + 1)
  simp only [Nat.add_sub_cancel] at hS
  set S := ∑ i ∈ Finset.range (E + 1), i
  have hχb : T.χx ((E * ν) • b) b = T.χx (E • b) b ^ ν := by rw [hw, thetaCharacter_nsmul_left₂ T _ hEb]
  set χc := T.χx ((E * ν) • b) c
  set χb := T.χx (E • b) b
  set χl := T.χx (E • b) (E • b)
  set ω := T.cx (E • b) ^ ν * T.χx (E • b) (c + b) ^ ν * T.χx (E • b) A
  set fX := f (c + b)
  have hχc : χc ≠ 0 := chi_ne T _ _
  have hχ1 : T.χx ((E * ν) • b) b ≠ 0 := chi_ne T _ _
  have hK : κ ^ E * (f (c + b + E • b)) ^ E = fX ^ E * χc ^ E * (χb ^ ν) ^ S := by
    rw [← hχb]
    field_simp at hPKc
    linear_combination hPKc
  rw [s1] at hK
  have hZ : ((χb ^ ν) ^ S) ^ 2 = χl ^ (ν * (E + 1)) := by
    rw [← hbb, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    rw [hS]; ring
  have htr : T.Tr (E * ν) b (fun Y => f Y ^ E) c = fX ^ E / χc := rfl
  rw [htr, e1, e2, s2, s1]
  have hω2 : T.cx (E • b) ^ ν * (T.χx (E • b) (c + b) * χl) ^ ν * T.χx (E • b) A = ω * χl ^ ν := by
    simp only [ω]; ring
  rw [hω2, ← mul_div_assoc, div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hχc)]
  linear_combination (κ ^ E * (fX * ω) ^ E + fX ^ E * χc ^ E * (χb ^ ν) ^ S) *
    fX ^ (2 * E ^ 2 + 2 * E + 2) * ω ^ (2 * E + 2) * hK +
    fX ^ (2 * E) * χc ^ (2 * E) * fX ^ (2 * E ^ 2 + 2 * E + 2) * ω ^ (2 * E + 2) * hZ

end PadicSections.G.ScaledTranslateSquare
