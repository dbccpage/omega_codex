import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.DegreeBoundStatements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.ValuationInequalities

noncomputable section

open Classical

namespace PadicSections.G.ScaledTranslatePower

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.IteratedTranslation PadicSections.G.ValuationBoundOfPower

theorem scaled_translate_factor_pow_eq {Ω : Type} [Field Ω] (a d g x q2 q3 χc : Ω) (ν E n K' : ℕ) (ha : a ≠ 0) (hd : d ≠ 0)
    (hg : g ≠ 0) (hχ : χc ≠ 0) (hK : K' * 2 = (E + 1) * E)
    (hx : x ^ (n ^ 2) = (d ^ 2) ^ (E * ν)) (h2 : q2 ^ (n ^ 2) = a * d * g)
    (h3 : q3 ^ (n ^ 2) = a * d ^ ((E + 1) ^ 2) * g ^ (E + 1)) :
    (q2 ^ (ν * E * (E + 1)) / q3 ^ (ν * E) * (χc ^ E * x ^ K') / χc ^ E) ^ (n ^ 2) =
      a ^ (ν * E ^ 2) := by
  have e1 : q2 ^ (ν * E * (E + 1)) / q3 ^ (ν * E) * (χc ^ E * x ^ K') / χc ^ E =
      q2 ^ (ν * E * (E + 1)) / q3 ^ (ν * E) * x ^ K' := by
    field_simp
  have k2 : (q2 ^ (ν * E * (E + 1))) ^ (n ^ 2) = (a * d * g) ^ (ν * E * (E + 1)) := by
    rw [← pow_mul, mul_comm, pow_mul, h2]
  have k3 : (q3 ^ (ν * E)) ^ (n ^ 2) = (a * d ^ ((E + 1) ^ 2) * g ^ (E + 1)) ^ (ν * E) := by
    rw [← pow_mul, mul_comm, pow_mul, h3]
  have kx : (x ^ K') ^ (n ^ 2) = (d ^ 2) ^ (E * ν * K') := by
    rw [← pow_mul, mul_comm, pow_mul, hx, ← pow_mul]
  have h3' : (a * d ^ ((E + 1) ^ 2) * g ^ (E + 1)) ^ (ν * E) ≠ 0 := by
    apply pow_ne_zero; exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ hd)) (pow_ne_zero _ hg)
  rw [e1, mul_pow, div_pow, k2, k3, kx, div_mul_eq_mul_div, div_eq_iff h3']
  have e2 : (d ^ 2) ^ (E * ν * K') = d ^ (E * ν * ((E + 1) * E)) := by
    rw [← pow_mul, ← hK]; ring_nf
  rw [e2]; ring

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem psi_pow {p h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (hQ : ∀ (a : ℕ) (y : T.M), y ∈ T.Λ → T.cx (a • y) = T.cx y ^ (a ^ 2))
    (ν E n : ℕ) (hE : E ≠ 0) (b c β : T.M) (f : T.M → Ω) (κ : Ω)
    (hEb : E • b ∈ T.Λ) (hnb : n • b ∈ T.Λ) (hnw : n • (c + β) ∈ T.Λ)
    (hPK : (fun g : T.M → Ω => κ • T.Tr (E * ν) b g)^[E] (fun Y => f Y ^ E) = fun Y => f Y ^ E)
    (hn0 : n ≠ 0) (q2 q3 : Ω) (h2 : q2 ^ (n ^ 2) = T.cx (n • (c + b + β)))
    (h3 : q3 ^ (n ^ 2) = T.cx (n • (c + (E + 1) • b + β))) (hf : f (c + b) ≠ 0) :
    f (c + (E + 1) • b) ≠ 0 ∧ ∃ B : Ω, B ^ (n ^ 2) = T.cx (n • (c + β)) ^ (ν * E ^ 2) ∧
      (κ * T.Tr (E * ν) b (fun Y => f Y ^ E) c) ^ E =
        (f (c + b) / q2 ^ ν) ^ (E * (E + 1)) / (f (c + (E + 1) • b) / q3 ^ ν) ^ E * B := by
  have hlam : (E * ν) • b ∈ T.Λ := by rw [mul_comm, mul_smul]; exact T.Λ.nsmul_mem hEb ν
  have hprod : ∀ X, ∏ i ∈ Finset.range E, T.χx ((E * ν) • b) (X + b + i • b) =
      T.χx ((E * ν) • b) X ^ E * T.χx ((E * ν) • b) b ^ (∑ i ∈ Finset.range (E + 1), i) := by
    intro X
    have hi : ∀ i : ℕ, T.χx ((E * ν) • b) (X + b + i • b) =
        T.χx ((E * ν) • b) X * T.χx ((E * ν) • b) b ^ (i + 1) := by
      intro i
      have eb : b + i • b = (i + 1) • b := by rw [add_nsmul, one_nsmul, add_comm]
      rw [add_assoc, eb, thetaCharacter_add_right T _ hlam, thetaCharacter_nsmul_right₂ T _ hlam]
    rw [Finset.prod_congr rfl (fun i _ => hi i), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, Finset.prod_pow_eq_pow_sum, Finset.sum_range_succ' (fun i => i)]
    simp
  have hPKc := congrFun hPK (c + b)
  rw [iter_smul] at hPKc
  simp only [Pi.smul_apply, smul_eq_mul] at hPKc
  rw [iter_tr, hprod] at hPKc
  have hX3 : c + b + E • b = c + (E + 1) • b := by rw [add_assoc, add_nsmul, one_nsmul, add_comm b]
  rw [hX3] at hPKc
  have hχc := chi_ne T ((E * ν) • b) c
  have hx0 := chi_ne T ((E * ν) • b) b
  have hD : T.χx ((E * ν) • b) c ^ E * T.χx ((E * ν) • b) b ^ (∑ i ∈ Finset.range (E + 1), i) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hχc) (pow_ne_zero _ hx0)
  have hf3 : f (c + (E + 1) • b) ≠ 0 := by
    intro h0
    have : f (c + b) ^ E = 0 := by rw [← hPKc, h0, zero_pow hE]; simp
    exact hf (pow_eq_zero_iff hE |>.1 this)
  have hq2 : q2 ≠ 0 := by
    intro h0; rw [h0, zero_pow (pow_ne_zero 2 hn0)] at h2; exact thetaMultiplier_ne_zero₃ T _ h2.symm
  have hq3 : q3 ≠ 0 := by
    intro h0; rw [h0, zero_pow (pow_ne_zero 2 hn0)] at h3; exact thetaMultiplier_ne_zero₃ T _ h3.symm
  refine ⟨hf3, q2 ^ (ν * E * (E + 1)) / q3 ^ (ν * E) *
    (T.χx ((E * ν) • b) c ^ E * T.χx ((E * ν) • b) b ^ (∑ i ∈ Finset.range (E + 1), i)) /
      T.χx ((E * ν) • b) c ^ E, ?_, ?_⟩
  · have hw := hnw
    have eu2 : n • (c + b + β) = n • (c + β) + n • b := by
      rw [smul_add, smul_add, smul_add]; abel
    have eu3 : n • (c + (E + 1) • b + β) = n • (c + β) + (E + 1) • (n • b) := by
      rw [smul_add, smul_add, smul_add, smul_comm n (E + 1) b]; abel
    rw [eu2, thetaMultiplier_add T hT _ _ hw hnb] at h2
    rw [eu3, thetaMultiplier_add T hT _ _ hw (T.Λ.nsmul_mem hnb _), hQ _ _ hnb, thetaCharacter_nsmul_right₂ T _ hw] at h3
    apply scaled_translate_factor_pow_eq _ _ _ _ _ _ _ ν E n _ (thetaMultiplier_ne_zero₃ T _) (thetaMultiplier_ne_zero₃ T _) (chi_ne T _ _) hχc
      (Finset.sum_range_id_mul_two (E + 1)) _ h2 h3
    have ex : T.χx ((E * ν) • b) b ^ n = T.χx (n • b) b ^ (E * ν) := by
      rw [← thetaCharacter_nsmul_right₂ T _ hlam, chi_symm T hT _ _ hlam hnb, thetaCharacter_nsmul_right₂ T _ hnb]
    rw [pow_two, pow_mul, ex, ← pow_mul, mul_comm (E * ν) n, pow_mul, ← thetaCharacter_nsmul_right₂ T _ hnb,
      chi_self T hT hQ _ hnb]
  · simp only [ThetaVarietyData.Tr]
    have hk : κ ^ E = f (c + b) ^ E *
        (T.χx ((E * ν) • b) c ^ E * T.χx ((E * ν) • b) b ^ (∑ i ∈ Finset.range (E + 1), i)) /
          f (c + (E + 1) • b) ^ E := by
      rw [eq_div_iff (pow_ne_zero _ hf3), ← hPKc]; field_simp
    rw [mul_pow, hk]
    simp only [div_pow, ← pow_mul]
    field_simp
    ring

end PadicSections.G.ScaledTranslatePower
