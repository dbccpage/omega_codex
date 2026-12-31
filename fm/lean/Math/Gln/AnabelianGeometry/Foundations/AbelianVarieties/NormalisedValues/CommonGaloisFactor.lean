import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.CharactersAlongProgressions

noncomputable section

open Classical

namespace PadicSections.G.CommonGaloisFactor

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.SingleLevelData PadicSections.G.ValuesInBaseField PadicSections.G.IteratedTranslation PadicSections.G.QuadraticRecurrence
  PadicSections.G.ThetaQuasiPeriodicity PadicSections.G.ScaledTranslateSquare PadicSections.G.CharactersAlongProgressions

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem sig_pow {p h : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (hS0a : S0a) (ν E : ℕ) (hν : 2 ≤ ν) (hE : 1 ≤ E) (A : T.M) (hA : T.IsFixedOverSubfield (k0 K k Ω) A)
    (f : T.M → Ω) (hf : f ∈ T.Sec (k0 K k Ω) ν A) (σ : Ω ≃ₐ[K] Ω) (Q : T.M → Ωˣ) (hQd : IsQuadraticUnitsFunction Q)
    (a : Ωˣ) (η : T.M →+ Additive Ωˣ)
    (hfa : ∀ X, f (σ • X) = (a : Ω) * ((Additive.toMul (η X) : Ωˣ) : Ω) * ((Q X : Ω) ^ ν * σ (f X)))
    (c : T.M) (hμ : σ • c - c ∈ T.Λ) :
    ∃ G : Ω, G ≠ 0 ∧ ∀ (b : T.M) (κ : Ω), E • b ∈ T.Λ → σ • b - b ∈ T.Λ →
      (fun g : T.M → Ω => κ • T.Tr (E * ν) b g)^[E] (fun Y => f Y ^ E) = (fun Y => f Y ^ E) →
      σ ((κ * T.Tr (E * ν) b (fun Y => f Y ^ E) c) ^ (2 * E)) =
        (κ * T.Tr (E * ν) b (fun Y => f Y ^ E) c) ^ (2 * E) * G := by
  set μ := σ • c - c with hμdef
  set ηc : Ω := ((Additive.toMul (η c) : Ωˣ) : Ω)
  have hηc : ηc ≠ 0 := Units.ne_zero _
  set G0 : Ω := (T.cx μ ^ ν * T.χx μ c ^ ν * T.χx μ A) * ((a : Ω) * ηc * (Q c : Ω) ^ ν)⁻¹
  have hG0 : G0 ≠ 0 := by
    simp only [G0]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (thetaMultiplier_ne_zero₃ T μ)) (pow_ne_zero _ (chi_ne T μ c)))
      (chi_ne T μ A)) (inv_ne_zero (mul_ne_zero (mul_ne_zero (Units.ne_zero a) hηc)
        (pow_ne_zero _ (Units.ne_zero _))))
  refine ⟨G0 ^ (2 * E ^ 2), pow_ne_zero _ hG0, ?_⟩
  intro b κ hEb hδ hPK
  set δ := σ • b - b with hδdef
  set ηb : Ω := ((Additive.toMul (η b) : Ωˣ) : Ω)
  have hηb : ηb ≠ 0 := Units.ne_zero _
  set v : ℕ → Ω := fun s => (T.cx (μ + s • δ) ^ ν *
      (T.χx μ c * (T.χx μ b * T.χx δ c) ^ s * T.χx δ b ^ (s * s)) ^ ν *
      (T.χx μ A * T.χx δ A ^ s)) * ((a : Ω) * ηc * ηb ^ s * (Q (c + s • b) : Ω) ^ ν)⁻¹ with hvdef
  have hRc : HasConstantSecondRatio v := rc_mul _ _ (rc_mul _ _ (rc_mul _ _ (rc_pow _ (character_along_progression T hT μ δ hμ hδ) ν)
    (rc_pow _ (rc_quad _ _ _) ν)) (rc_geom _ _)) (rc_inv _ (rc_mul _ _ (rc_geom _ _)
      (rc_pow _ (rc_Q Q hQd c b) ν)))
  have hy : ∀ s : ℕ, μ + s • δ ∈ T.Λ := fun s => T.Λ.add_mem hμ (T.Λ.nsmul_mem hδ s)
  have hnz : ∀ s, v s ≠ 0 := by
    intro s
    have h1 : T.χx μ c * (T.χx μ b * T.χx δ c) ^ s * T.χx δ b ^ (s * s) ≠ 0 := by
      rw [← chi_close T μ δ c b hμ hδ s]; exact chi_ne T _ _
    have h2 : T.χx μ A * T.χx δ A ^ s ≠ 0 := by
      rw [← chi_lin T μ δ A hμ hδ s]; exact chi_ne T _ _
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (thetaMultiplier_ne_zero₃ T _)) (pow_ne_zero _ h1)) h2)
      (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (Units.ne_zero a) hηc)
        (pow_ne_zero _ hηb)) (pow_ne_zero _ (Units.ne_zero _))))
  have hv : ∀ s : ℕ, σ (f (c + s • b)) = f (c + s • b) * v s := by
    intro s
    have hX : σ • (c + s • b) = (c + s • b) + (μ + s • δ) := by
      rw [smul_add, smul_comm σ s b]
      simp only [hμdef, hδdef, smul_sub]
      abel
    have h1 := hfa (c + s • b)
    rw [hX, sec_shift hp hU T hT hS0a ν hν A hA f hf _ _ (hy s), chi_close T μ δ c b hμ hδ s,
      chi_lin T μ δ A hμ hδ s, eta_lin] at h1
    have hD : (a : Ω) * ηc * ηb ^ s * (Q (c + s • b) : Ω) ^ ν ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (Units.ne_zero a) hηc) (pow_ne_zero _ hηb))
        (pow_ne_zero _ (Units.ne_zero _))
    simp only [hvdef]
    rw [← div_eq_mul_inv, mul_div_assoc', eq_div_iff hD]
    linear_combination -h1
  have hv1 : σ (f (c + b)) = f (c + b) * v 1 := by
    have := hv 1
    rwa [one_nsmul] at this
  have hv0 : v 0 = G0 := by
    simp only [hvdef, G0, zero_smul, add_zero, pow_zero, mul_one, mul_zero]
  have hm := pow_mul_pow_eq_of_constantSecondRatio v hnz hRc E
  rw [hv0] at hm
  have hsq := psi_sq hp hU T hT hS0a ν E hν A hA f hf b hEb κ hPK c
  set P := κ * T.Tr (E * ν) b (fun Y => f Y ^ E) c with hPdef
  have hσ := congrArg σ hsq
  simp only [map_mul, map_pow] at hσ
  rw [hv (E + 1), hv (2 * E + 1), hv1] at hσ
  rw [map_pow]
  by_cases h0 : f (c + (E + 1) • b) = 0
  · have hsh := sec_shift hp hU T hT hS0a ν hν A hA f hf (c + b) (E • b) hEb
    have e1 : c + (E + 1) • b = c + b + E • b := by rw [add_nsmul, one_nsmul]; abel
    rw [← e1, h0] at hsh
    have hω : T.cx (E • b) ^ ν * T.χx (E • b) (c + b) ^ ν * T.χx (E • b) A ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (thetaMultiplier_ne_zero₃ T _)) (pow_ne_zero _ (chi_ne T _ _))) (chi_ne T _ _)
    have hf1 : f (c + b) = 0 := by
      rcases mul_eq_zero.1 hsh.symm with h | h
      · exact h
      · exact absurd h hω
    have hP : P = 0 := by
      simp only [hPdef, ThetaVarietyData.Tr, hf1, zero_pow (Nat.one_le_iff_ne_zero.1 hE), zero_div, mul_zero]
    rw [hP, map_zero, zero_pow (by omega : 2 * E ≠ 0), zero_mul]
  · have hX0 : (f (c + (E + 1) • b) * v (E + 1)) ^ (4 * E + 2) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero h0 (hnz _))
    apply mul_right_cancel₀ hX0
    linear_combination hσ - (v 1 ^ ((2 * E + 1) * (E + 1)) * v (2 * E + 1) ^ (E + 1)) * hsq +
      (P ^ (2 * E) * f (c + (E + 1) • b) ^ (4 * E + 2)) * hm

end PadicSections.G.CommonGaloisFactor
