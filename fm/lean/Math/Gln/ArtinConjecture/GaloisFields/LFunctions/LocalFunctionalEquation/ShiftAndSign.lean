import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.GammaFactorUniqueness
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.DualZetaIntegral
set_option autoImplicit false
open MeasureTheory Matrix Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalRankinSelbergIntegrals
open ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF}

theorem quot_shift {P Ψ e : ℂ → ℂ} (h : LocalCorrespondence.Quot x P Ψ e) :
    LocalCorrespondence.Quot x (fun s => P (1 / 2 + s)) (fun s => Ψ (1 / 2 + s)) (fun s => e (1 / 2 + s)) := by
  obtain ⟨⟨p, N, hp⟩, c, hc⟩ := h
  have hq := residueCard_cast_ne_zero₁₁ x
  set b : ℂ := (x.q : ℂ) ^ (1 / 2 : ℂ) with hb
  have b0 : b ≠ 0 := by rw [hb]; exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hq
  refine ⟨⟨C (b ^ N)⁻¹ * p.comp (C b * X), N, fun s => ?_⟩, c - 1 / 2, fun s hs => hc _ (by simp; linarith)⟩
  have e1 := hp (1 / 2 + s)
  rw [Complex.cpow_add _ _ hq, ← hb] at e1
  simp only [eval_mul, eval_C, eval_comp, eval_X]
  rw [← e1, mul_pow]
  field_simp

theorem sign_one (ω : x.Kˣ →* ℂˣ) {n : ℕ} (hn : Odd n) : (ω (-1) : ℂ) ^ (n - 1) = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [show 2 * k + 1 - 1 = 2 * k by omega, pow_mul, ← Units.val_pow_eq_pow_val, ← map_pow]
  simp

theorem rankinSelbergFunctionalEquationOddRank_of (hc : CentralCharacterExists) (hf : JShiftSt) : RankinSelbergFunctionalEquationOddRank := by
  intro x D n r hr0 hrn hodd σ σ' gσ gσ' P Pd ε hL hN V hV W' hW'
  obtain ⟨ω, hω⟩ := hc x r σ'
  obtain ⟨e, e', hq, hq', hfe⟩ := hf x D n r σ σ' P Pd ε hr0 hrn gσ gσ' hL ω hω V hV W' hW'
  refine ⟨fun s => e (1 / 2 + s), ?_, ?_⟩
  · have := quot_shift hq
    simpa only [integral_eq_rankinSelbergZetaIntegral D hrn V W'] using this
  · obtain ⟨-, c2, hc2⟩ := hq'
    have hN0 := hN
    obtain ⟨⟨p, hp1, hpP⟩, ⟨pd, hpd1, hpPd⟩, -⟩ := hN
    have pne : p ≠ 0 := fun h => by simp [h] at hp1
    obtain ⟨R, hR⟩ := big_ne p pne
    obtain ⟨δ, hδ, hδ'⟩ := small_ne pd hpd1
    have hq1 : (1 : ℝ) < x.q := by exact_mod_cast q_gt_one x
    obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, ∀ t : ℝ, t < C1 → R < (x.q : ℝ) ^ (-(1 / 2 + t)) := by
      have hl : 0 < Real.log x.q := Real.log_pos hq1
      refine ⟨-1 / 2 - |R| / Real.log x.q, fun t ht => ?_⟩
      rw [Real.rpow_def_of_pos (by linarith)]
      have h1 : |R| < Real.log x.q * (-(1 / 2 + t)) := by
        have : |R| / Real.log x.q < -(1 / 2 + t) := by linarith
        rw [div_lt_iff₀ hl] at this; linarith
      linarith [Real.add_one_le_exp (Real.log x.q * (-(1 / 2 + t))), le_abs_self R]
    obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, ∀ t : ℝ, t < C2 → (x.q : ℝ) ^ (-(1 / 2 - t)) < δ := by
      have hl : 0 < Real.log x.q := Real.log_pos hq1
      refine ⟨1 / 2 + Real.log δ / Real.log x.q, fun t ht => ?_⟩
      rw [Real.rpow_def_of_pos (by linarith)]
      have h1 : Real.log x.q * (-(1 / 2 - t)) < Real.log δ := by
        have : -(1 / 2 - t) < Real.log δ / Real.log x.q := by linarith
        rw [lt_div_iff₀ hl] at this; linarith
      calc Real.exp (Real.log x.q * (-(1 / 2 - t))) < Real.exp (Real.log δ) := Real.exp_lt_exp.2 h1
        _ = δ := Real.exp_log hδ
    refine ⟨min (1 / 2 - c2) (min C1 C2), fun s hs => ?_⟩
    simp only [lt_min_iff] at hs
    have P0 : P (1 / 2 + s) ≠ 0 := by
      rw [hpP]; apply hR; rw [norm_residueCard_cpow₂]; simpa using hC1 s.re hs.2.1
    have Pd0 : Pd (1 / 2 - s) ≠ 0 := by
      rw [hpPd]; apply hδ'; rw [norm_residueCard_cpow₂]; simpa [sub_eq_add_neg] using hC2 s.re hs.2.2
    have E1 := hc2 (1 / 2 - s) (by simp; linarith [hs.1])
    have E2 := hfe (1 / 2 + s)
    rw [sign_one ω hodd, one_mul, show 1 - (1 / 2 + s) = 1 / 2 - s by ring] at E2
    rw [dual_psi D hrn V W', gam_eq D hrn σ σ' hω hL hN0,
      show 1 - (1 / 2 + s) = 1 / 2 - s by ring]
    show _ = ε (1 / 2 + s) * P (1 / 2 + s) / Pd (1 / 2 - s) * e (1 / 2 + s) / P (1 / 2 + s)
    rw [div_mul_eq_mul_div, div_div, eq_div_iff (mul_ne_zero Pd0 P0)]
    linear_combination P (1 / 2 + s) * (E1.symm.trans E2)

end ArtinGaloisProofs.LocalRankinSelbergIntegrals
