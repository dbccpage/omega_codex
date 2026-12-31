import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Gaussians.MomentIntegrals

open Filter Complex MeasureTheory Set
open scoped Topology ComplexConjugate SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaussianFourierTransform
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜]

def sg (i : ℤ) : ℝ := if 0 ≤ i then -1 else 1

theorem sign_mul_self₃ (i : ℤ) : sg i * sg i = 1 := by unfold sg; split_ifs <;> norm_num

theorem gaussian_eq_pow_mul_exp (i : ℤ) (t : 𝕜) : gau i t = ce (sg i) t ^ wt 𝕜 i * ((Real.exp (-Real.pi * dd 𝕜 * ‖t‖ ^ 2) : ℝ) : ℂ) := by
  unfold gau sg
  split_ifs <;> simp [cc, ce]

theorem M_wt [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (hg : GaussianIsSchwartz) (i : ℤ) : M μ (wt 𝕜 i) := by
  obtain ⟨Φ, hΦ⟩ := hg 𝕜 i
  have h := (Φ.integrable (μ := μ)).norm
  refine h.congr (Eventually.of_forall fun x => ?_)
  show ‖Φ x‖ = _
  rw [hΦ, gaussian_eq_pow_mul_exp, norm_mul, norm_pow, norm_ce_eq _ (sign_mul_self₃ i), norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem main : St_rc → GaussianIsSchwartz → WeightedGaussianFourier := by
  intro hrc hg 𝕜 _ _ _ μ hμ i y
  have := hμ.1
  have hF : F1 μ (gau i) y = ∫ x, E (sg i) y (wt 𝕜 i) x ∂μ := by
    unfold F1
    congr 1; ext x
    rw [gaussian_eq_pow_mul_exp, E, Q, ek, mul_assoc, ofReal_exp, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hw : wt 𝕜 (-i) = wt 𝕜 i := by
    unfold wt; split_ifs
    · rw [Int.neg_emod_two]
    · simp
  have hc : ce (sg (-i)) y ^ wt 𝕜 i = ce (-sg i) y ^ wt 𝕜 i := by
    rcases eq_or_ne i 0 with rfl | hi
    · have : wt 𝕜 0 = 0 := by simp [wt]
      simp [this]
    · congr 2
      unfold sg
      split_ifs <;> first | omega | norm_num
  have hP : (∀ n ≤ wt 𝕜 i, M μ n) ∧ (RCLike.im (RCLike.I : 𝕜) = 1 ∨ wt 𝕜 i ≤ 1) := by
    rcases (hrc 𝕜).2.2.2 with ⟨hd, -⟩ | ⟨hd, hb⟩
    · have h1 : wt 𝕜 i ≤ 1 := by simp only [wt, hd, if_true]; omega
      refine ⟨fun n hn => ?_, Or.inr h1⟩
      have e0 : wt 𝕜 0 = 0 := by simp [wt]
      have e1 : wt 𝕜 1 = 1 := by simp [wt, hd]
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl
      · simpa [e0] using M_wt μ hg 0
      · simpa [e1] using M_wt μ hg 1
    · refine ⟨fun n _ => ?_, Or.inl ?_⟩
      · have e : wt 𝕜 (n : ℤ) = n := by simp [wt, hd]
        simpa [e] using M_wt μ hg (n : ℤ)
      · obtain ⟨x, hx⟩ := hb.2 I
        have h1 : RCLike.im x = 1 := by
          have := congrArg Complex.im hx
          simpa [cc] using this
        have := RCLike.I_im' x
        rw [h1] at this; simpa using this
  rw [hF, all hμ (sg i) (sign_mul_self₃ i) y _ hP.1 hP.2, gaussian_eq_pow_mul_exp, hw, hc, mul_pow, mul_assoc, ofReal_exp]
  congr 3; push_cast; ring

end GeneralLinearForms.Proofs₂.GaussianFourierTransform
