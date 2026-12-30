import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.RankTwoLemmas

open Complex CongruenceSubgroup ModularForm EisensteinSeries
open UpperHalfPlane hiding I
open FiniteCoverTheory.Statement (IsHolomorphicEigenform)
open scoped MatrixGroups Real

noncomputable section
namespace GeneralLinearForms.Examples₂.RamanujanDeltaProperties

theorem tau_zero : tau 0 = 0 := CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
theorem tau_one : tau 1 = 1 := discriminant_qExpansion_coeff_one

theorem tau_two : tau 2 = -24 := by
  let F : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E₄.pow 3) - ModularForm.mcast (by decide) (E₆.pow 2)
  have h1 : qExpansion 1 F = qExpansion 1 E₄ * qExpansion 1 E₄ * qExpansion 1 E₄ - qExpansion 1 E₆ * qExpansion 1 E₆ := by
    simp only [F, FunLike.coe_sub, coe_mcast, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
    ring
  have h2 : ((1728 : ℂ) • CuspForm.discriminant : ℍ → ℂ) = F := by
    funext z
    have : F z = E₄ z ^ 3 - E₆ z ^ 2 := by simp only [F, coe_mcast, coe_pow, sub_apply, Pi.pow_apply]
    rw [this, Pi.smul_apply, CuspForm.coe_discriminant, discriminant_eq_E₄_cube_sub_E₆_sq, smul_eq_mul]; ring
  have h3 := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (1728 : ℂ) CuspForm.discriminant
  rw [h2, h1] at h3
  have s3 : ArithmeticFunction.sigma 3 2 = 9 := by decide +kernel
  have s5 : ArithmeticFunction.sigma 5 2 = 33 := by decide +kernel
  have e4 : (qExpansion 1 E₄).coeff 2 = 2160 := by
    norm_num [E_qExpansion_coeff _ ⟨2, rfl⟩, show bernoulli 4 = -1 / 30 by decide +kernel, s3]
  have e6 : (qExpansion 1 E₆).coeff 2 = -16632 := by
    norm_num [E_qExpansion_coeff _ ⟨3, rfl⟩, show bernoulli 6 = 1 / 42 by decide +kernel, s5]
  have h4 := congrArg (PowerSeries.coeff 2) h3
  norm_num [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, E₄_qExpansion_coeff_one, E₆_qExpansion_coeff_one,
    E_qExpansion_coeff_zero _ ⟨2, rfl⟩, E_qExpansion_coeff_zero _ ⟨3, rfl⟩, e4, e6, -PowerSeries.coeff_zero_eq_constantCoeff] at h4
  unfold tau
  linear_combination (-1 / 1728 : ℂ) * h4

def e (w : ℂ) : ℂ := cexp (2 * π * I * w)

theorem hasSum (w : ℂ) (hw : 0 < w.im) : HasSum (fun m => tau m * e w ^ m) (discriminant (ofComplex w)) := by
  have := ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos one_mem_strictPeriods_SL (ofComplex w)
  simpa [Function.Periodic.qParam, ofComplex_apply_of_im_pos hw, tau, e] using this

variable {p : ℕ}

theorem hasSum_up (hp : 0 < p) (z : ℍ) :
    HasSum (fun n => (if p ∣ n then tau (n / p) else 0) * e z ^ n) (discriminant (ofComplex (p * z))) := by
  rw [← (mul_right_injective₀ hp.ne').hasSum_iff]
  · convert hasSum (p * z) (by simpa [hp] using z.im_pos) using 2 with m
    have : e (p * z) = e z ^ p := by rw [e, e, ← exp_nat_mul]; congr 1; ring
    simp [this, pow_mul, Nat.mul_div_cancel_left _ hp]
  · intro n hn
    rw [ite_eq_right, zero_mul]
    rintro ⟨c, rfl⟩; exact hn ⟨c, rfl⟩

theorem hasSum_down (hp : 0 < p) (z : ℍ) :
    HasSum (fun n => tau (p * n) * e z ^ n) ((∑ b ∈ .range p, discriminant (ofComplex ((z + b) / p))) / p) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have ζ := isPrimitiveRoot_exp p hp.ne'
  have he (b : ℕ) : e ((z + b) / p) = e (z / p) * cexp (2 * π * I / p) ^ b := by
    rw [e, e, ← exp_nat_mul, ← exp_add]; congr 1; ring
  have h := (hasSum_sum (s := .range p) fun b _ => hasSum ((z + b) / p)
    (by rw [div_natCast_im]; exact div_pos (by simpa using z.im_pos) (by exact_mod_cast hp))).div_const (p : ℂ)
  have h' (m : ℕ) : ∑ b ∈ .range p, tau m * e ((z + b) / p) ^ m = tau m * e (z / p) ^ m * ∑ b ∈ .range p, (cexp (2 * π * I / p) ^ m) ^ b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [he, mul_pow, ← pow_mul, ← pow_mul, mul_comm b m, mul_assoc (tau m)]
  simp only [h'] at h
  rw [← (mul_right_injective₀ hp.ne').hasSum_iff] at h
  · convert h using 2 with m
    have : e z = e (z / p) ^ p := by rw [e, e, ← exp_nat_mul]; congr 1; field_simp
    simp only [Function.comp, this, pow_mul, ζ.pow_eq_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp
  · intro n hn
    have h1 : cexp (2 * π * I / p) ^ n ≠ 1 := fun h => by
      obtain ⟨c, rfl⟩ := (ζ.pow_eq_one_iff_dvd n).1 h; exact hn ⟨c, rfl⟩
    rw [geom_sum_eq h1, ← pow_mul, mul_comm n p, pow_mul, ζ.pow_eq_one]; simp

theorem rel (hp : 0 < p) (a : ℂ) (h : ∀ z : ℍ, (p : ℂ) ^ 11 * discriminant (ofComplex (p * z)) +
    (∑ b ∈ .range p, discriminant (ofComplex ((z + b) / p))) / p = a * discriminant z) (n : ℕ) :
    a * tau n = tau (p * n) + if p ∣ n then p ^ 11 * tau (n / p) else 0 := by
  have h1 := ModularFormClass.qExpansion_coeff_unique (c := fun n => tau (p * n) + if p ∣ n then p ^ 11 * tau (n / p) else 0)
    one_pos one_mem_strictPeriods_SL (f := a • CuspForm.discriminant) (k := 12) (fun z => by
      have := ((hasSum_up hp z).mul_left ((p : ℂ) ^ 11)).add (hasSum_down hp z)
      rw [h] at this
      change HasSum _ (a * discriminant z)
      convert this using 2 with m
      have : Function.Periodic.qParam 1 z = e z := by simp [Function.Periodic.qParam, e]
      rw [this, smul_eq_mul]; split_ifs <;> ring) n
  have h2 := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL a CuspForm.discriminant
  exact ((h1.trans (congrArg (PowerSeries.coeff n) h2)).trans (by simp [tau])).symm

end GeneralLinearForms.Examples₂.RamanujanDeltaProperties

namespace GeneralLinearForms.Examples₂
open RamanujanDeltaProperties

theorem s_tau : St_tau := by
  obtain ⟨f, a, hf, h⟩ := FiniteCoverTheory.Rational.examples.delta
  have hf' : ⇑f = discriminant := funext hf
  have key (p : ℕ) (hp : p.Prime) := rel hp.pos (a p) fun z => by
    have := h.hecke p hp hp.not_dvd_one z
    rw [hf', MulChar.one_apply (isUnit_of_subsingleton _), one_mul, show (12 : ℤ) - 1 = (11 : ℕ) from rfl, zpow_natCast] at this
    exact this
  have ha (p : ℕ) (hp : p.Prime) : a p = tau p := by simpa [tau_one, hp.ne_one] using key p hp 1
  exact ⟨⟨f, hf', h.modular, h.ne_zero, fun p hp hN z => ha p hp ▸ h.hecke p hp hN z⟩, tau_two, fun p n hp => ha p hp ▸ key p hp n⟩

end GeneralLinearForms.Examples₂
