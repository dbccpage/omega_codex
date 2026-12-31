import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Gaussians.PointwiseIdentities

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaussianZetaIntegral
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem main : St_rc → ModulusCharacterKernelRules → St_pol → GaussianTateIntegral := by
  intro hrc _ polarization_condition 𝕜 _ _ _ μ hμ
  obtain ⟨c, hc, hp⟩ := polarization_condition 𝕜 μ hμ
  refine ⟨c / 2, by simpa using hc.ne', fun i s hs => ?_⟩
  have core : ∀ F : ℝ → ℂ, (∀ t : 𝕜ˣ, gau i t.val * ch (i, s) t = F (md t.val)) →
      Z1 μ (gau i) (i, s) = c * ∫ r in Ioi (0 : ℝ), F r / r := by
    intro F hF
    have h := (hp 0 F).1
    have w0 : wt 𝕜 0 = 0 := by simp [wt]
    rw [if_pos w0] at h
    rw [← h]
    unfold Z1
    congr 1
    funext t
    rw [hF t]
    simp [ch]
  obtain ⟨hadd, -, -, hcase⟩ := hrc 𝕜
  have hx : ∀ t : 𝕜ˣ, ‖t.val‖ = ‖cc t.val‖ := fun t => ((hadd t.val t.val).2.2).symm
  have hz : ∀ t : 𝕜ˣ, cc t.val ≠ 0 := fun t => by
    rw [← norm_ne_zero_iff, ← hx t]; exact norm_ne_zero_iff.2 t.ne_zero
  rcases hcase with ⟨hd, him⟩ | ⟨hd, -⟩
  · have hs' : 0 < (s + ((i % 2).toNat : ℕ)).re := by
      rw [add_re, natCast_re]; positivity
    rw [core (fun r => (r : ℂ) ^ (s + ((i % 2).toNat : ℕ)) * (Real.exp (-Real.pi * 1 * r ^ 2) : ℝ)) ?_, integral_cpow_mul_gaussian_div_eq_gammaReal _ hs']
    · simp only [iL, wt, hd, if_true]
      have := Gammaℝ_ne_zero_of_re_pos hs'
      field_simp
    · intro t
      have hi : (cc t.val).im = 0 := by simp [cc, him t.val]
      simp only [gau, ch, md, wt, hd, if_true, pow_one, Nat.cast_one, hx t]
      exact ptR _ (hz t) hi i s _
  · have hs' : 0 < (s + (i.natAbs : ℂ) / 2).re := by
      have : ((i.natAbs : ℂ) / 2).re = (i.natAbs : ℝ) / 2 := by simp
      rw [add_re, this]; positivity
    rw [core (fun r => (r : ℂ) ^ (s + (i.natAbs : ℂ) / 2) * (Real.exp (-Real.pi * 2 * r) : ℝ)) ?_, integral_cpow_mul_exp_div_eq_gammaComplex _ hs']
    · have h21 : ¬ ((2 : ℕ) = 1) := by norm_num
      simp only [iL, wt, hd, h21, if_false]
      have : Gammaℂ (s + (i.natAbs : ℂ) / 2) ≠ 0 := by
        rw [Gammaℂ_def]
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos hs')
        rw [Ne, cpow_eq_zero_iff]
        intro h
        exact (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) h.1
      rw [mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ this]
      push_cast
      ring
    · intro t
      have h21 : ¬ ((2 : ℕ) = 1) := by norm_num
      simp only [gau, ch, md, wt, hd, h21, if_false, Nat.cast_ofNat, hx t]
      exact ptC _ (hz t) i s _

end GeneralLinearForms.Proofs₂.GaussianZetaIntegral
