import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Kernels.CentralCharacterBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseDualKernels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

variable {n : ℕ}

theorem IG_volume_const_mul (F : GL (Fin n) ℝ → ℂ) (c : ℂ) : GeneralLinearIntegral volume (fun x => c * F x) = c * GeneralLinearIntegral volume F := by
  unfold GeneralLinearIntegral
  rw [← integral_const_mul]
  congr 1
  ext x
  unfold GeneralLinearForms.GodementJacquet.ex0
  split_ifs <;> simp [mul_div_assoc]

theorem conj_additiveChar_eq_neg (x : ℝ) : conj (ek x) = ek (-x) := by
  unfold ek
  rw [← exp_conj]
  congr 1
  simp only [map_mul, conj_ofReal, conj_I, map_ofNat, map_natCast, RCLike.re_to_real, ofReal_neg]
  ring

theorem main : RealKernelWithBumpAndCutoff → ConvolvedWhittakerFunctionBound → GodementJacquetEquationOfConvolution → RealPlaceWhittakerKernels := by
  intro hL hG hF m c r ε hc hε
  have hc0 : c ≠ 0 := by rcases hc with h | h <;> simp [h]
  obtain ⟨b, κ, a, h1, h2, h3, h4, h5, h6, h7, hD, a1, a2, a3, a4, hW⟩ := hL m c r ε hc0 hε
  refine ⟨b, κ, a, h1, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
  · rcases hc with h | h
    · subst h
      rw [if_pos rfl]
      refine ⟨a1, a2, fun u h hu => ?_, a4⟩
      simpa using a3 u h hu
    · subst h
      rw [if_neg (by decide)]
      refine ⟨continuous_conj.comp a1, by simp [a2], fun u h hu => ?_, fun h hh => ?_⟩
      · show conj (a (u * h)) = _ * conj (a h)
        rw [a3 u h hu, map_mul, conj_additiveChar_eq_neg]
        congr 2
        simp
      · obtain ⟨u, σ, t, q1, q2, q3, q4, q5⟩ := a4 h (fun e => hh (by simp [e]))
        exact ⟨u, σ, t, q1, q2, q3, q4, by simp [q5]⟩
  · intro W C ω cW tW gW zW
    have cen : ∀ z g, cvR W κ (blockScalarDiagonal (m + 1) z * g) = ω z * cvR W κ g := by
      intro z g
      unfold cvR
      rw [← IG_volume_const_mul]
      congr 1
      ext x
      rw [mul_assoc, zW, mul_assoc]
    refine ⟨fun h => hW W C cW gW tW h, ⟨⟨hG (m + 1) c r κ W C (by exact_mod_cast hc0) h6 h7 hD cW gW tW, r, fun z g => ?_⟩, ω, cen⟩,
      fun L hLL => hF (m + 1) r κ W C L h6 h7 cW gW hLL⟩
    rw [cen, norm_mul]
    by_cases h0 : ∃ g₀, W g₀ ≠ 0
    · obtain ⟨g₀, h0⟩ := h0
      exact mul_le_mul_of_nonneg_right (norm_centralCharacter_le W C r ω gW zW g₀ h0 z) (norm_nonneg _)
    · push Not at h0
      have : cvR W κ g = 0 := by
        unfold cvR
        have : (fun x => W (g * x) * κ x) = fun x => (0 : ℂ) * κ x := by ext x; rw [h0]
        rw [this, IG_volume_const_mul, zero_mul]
      simp [this]

end GeneralLinearForms.Proofs₂.ConverseDualKernels
