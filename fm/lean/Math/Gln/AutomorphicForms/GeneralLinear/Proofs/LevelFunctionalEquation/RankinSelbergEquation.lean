import Gln.AutomorphicForms.GeneralLinear.Proofs.LevelFunctionalEquation.DualZetaIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelRankinSelbergEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}
open GeneralLinearForms.Proofs₂.ConverseTheoremData

theorem wk2 {q x : ℝ} (hx : 0 ≤ x) (h : q⁻¹ ≤ x ∧ x ≤ q) : (q ^ 2)⁻¹ ≤ x ∧ x ≤ q ^ 2 := by
  rcases (hx.trans h.2).eq_or_lt with e | hq
  · subst e; simpa using h
  · have h1 : q * q⁻¹ ≤ q * q := mul_le_mul_of_nonneg_left (h.1.trans h.2) hq.le
    rw [mul_inv_cancel₀ hq.ne'] at h1
    have h2 : q ≤ q ^ 2 := by nlinarith [show 1 ≤ q by nlinarith]
    exact ⟨(inv_anti₀ hq h2).trans h.1, h.2.trans h2⟩

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → RecurrencesAndSeparation.CoefficientTranslationLinearity → GammaMultiplicativity.WhittakerOfDualFunction → ArchimedeanConverse.GaugeUnderDiagonalSigns → ArchimedeanConverse.WhittakerRestrictionGauge₂ → ArchimedeanConverse.FactorisableVectorForGivenLists → ArchimedeanConverse.St_kap → ArchimedeanConverse.GlobalFunctionalEquationSuccRank → ArchimedeanConverse.FinitePartFunctionalEquation → ArchimedeanConverse.UnitaryHaarProbabilityExists →
    LevelCuts.St_fac → LevelCuts.St_mu → LevelCuts.ZetaIntegralFiniteParts₂ → LevelFunctionalEquation.PartialRankinSelbergFunctionalEquation := by
  intro hb hW hcoL hd hgS hgF hgfA hkap hfeB hLa hnu hfac hmu hzs k _ _ _ _ A S M hA hDq hU m h0 φ hφ a b β L κ Φ M' N a' χ hlen hAG hLev hbd hMk hEq hDp hN hPt
  obtain ⟨κ₀, w0, Θ0, hG0, hw0⟩ := hfac k A S M hA hDq hU m a β Φ hAG hLev
  have hgf := hgfA k A m S (M ^ 5 ^ m) a β κ₀ hA hlen ⟨w0, Θ0, hG0, hw0⟩
  have hDq' := levelCondition_pow hDq (5 ^ m) (by positivity)
  have hN' : ∀ v, ‖pv v N.val‖ ≤ ‖pv v ((M ^ 5 ^ m) ^ 5 ^ m).val‖ := fun v => by
    rw [← pow_mul, ← mul_pow]; exact hN v
  obtain ⟨μ, u₀, hμ, hΛ, hΘ⟩ := hmu k A S (M ^ 5 ^ m) hA hDq' hU m N a' χ hDp hN' hPt
  obtain ⟨sh, hsh, hTy, hLevκ, hfc⟩ := hkap k A (m + 1) S S (M ^ 5 ^ m) a β κ₀ w0 Θ0 (Finset.Subset.refl _) hU (fun u hu z hz => wk2 (norm_nonneg z) (hbd u hu z hz)) hG0 hw0
  obtain ⟨wa, ne1, wb, hsup⟩ := hΛ _ hTy hLevκ
  obtain ⟨ν, hν⟩ := hnu ℝ m
  obtain ⟨hPar, hLl, hκ1, 𝒰, hCS, hSat, hMdK⟩ := hMk
  obtain ⟨ZA, ZB, za, zb, κ'', hZs, hza, hzb, hEu⟩ := hzs k A m ν h0 φ hφ S M' a b κ sh _ _ hA hν hU hsh wa wb hPar
  have hFE := dualZeta_functionalEquation hb hW hcoL hd hgS hgF hfeB A hA (β := β) hU hμ hsh hfc wa wb hΘ h0 φ hφ M' b κ
  obtain ⟨Λ₀, Λ', ⟨hFO, σ₀, hΛ₀⟩, -⟩ := hLa k A m ν h0 φ hφ S M' b κ sh _ _ ZA ZB β L _ 𝒰 hν hZs hgf hFE hLl hCS hSat hMdK
  have C := hb.cmp k (m + 1)
  have Cm := hb.cmp k m
  have a11 : act μ (fun g => κ₀ (EisensteinSums.cS S g)) (uh (EisensteinSums.cS S (1 : G k m))) = act μ (fun g => κ₀ (EisensteinSums.cS S g)) 1 := by
    rw [cS_one Cm, map_one]
  have hactionNeZero : act μ (fun g => κ₀ (EisensteinSums.cS S g)) (uh (EisensteinSums.cS S (1 : G k m))) ≠ 0 := by
    rw [a11]
    refine ne1 ?_
    show κ₀ (EisensteinSums.cS S 1) ≠ 0
    rw [cS_one C]
    exact hG0.2.2.2.2.2.2.2.2.1
  obtain ⟨c₀, hc₀, hzc⟩ := exists_za_eq_const_ne_zero hb hDp.ch hza hEq (fun h ho hne => by
    simp only [cS_on Cm S ho] at hne
    obtain ⟨y, x, h1, h2, h3, h4, h5⟩ := (hsup h ho).1 hne
    refine ⟨y, x, h1, h2, h3, h4, ?_⟩
    simp only [cS_on Cm S ho, a11]
    exact h5) hactionNeZero hκ1
  have hP : (∏ τ, ArchimedeanRankinSelberg.characterSignPow ℝ (m + 1) (L τ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ => characterSignPow_ne_zero₂ _ _
  obtain ⟨⟨Cb, hCb⟩, hDf⟩ := dualZeta_bd hzb (Bd := -(m * (m + 1) * 2 * 5 ^ m) * ln N) (fun h ho hne => by
    simp only [cS_on Cm S ho] at hne
    exact (hsup h ho).2 hne) (c₀ * ∏ τ, ArchimedeanRankinSelberg.characterSignPow ℝ (m + 1) (L τ))⁻¹
  have hEq2 : ∀ Y Y', IsEuler S (fun u => eulerFactorPolynomial (ten (a u) (b u))) Y → IsEuler S (fun u => eulerFactorPolynomial ((ten (a u) (b u)).map (·⁻¹))) Y' → ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
      c₀⁻¹ * Λ₀ s = Y s ∧ c₀⁻¹ * Λ₀ (1 - s) * GaussianGammaProductRight ℝ (∑ τ, ArchimedeanWhittaker.entrySums (β τ) (L τ)) (1 - s) =
        GaussianGammaProductLeft ℝ (∑ τ, ArchimedeanWhittaker.entrySums (β τ) (L τ)) (1 - s) * ((c₀ * ∏ τ, ArchimedeanRankinSelberg.characterSignPow ℝ (m + 1) (L τ))⁻¹ * zb s) * Y' s := by
    intro Y Y' hY hY'
    simp only [tensor_map_inv₂] at hY'
    obtain ⟨σ₁, h₁⟩ := hEu Y Y' hY hY'
    refine ⟨max σ₀ σ₁, fun s hs => ?_⟩
    obtain ⟨g1, g2⟩ := hΛ₀ s (lt_of_le_of_lt (le_max_left _ _) hs)
    obtain ⟨g3, g4⟩ := h₁ s (lt_of_le_of_lt (le_max_right _ _) hs)
    refine ⟨by rw [g1, g3, hzc, inv_mul_cancel_left₀ hc₀], ?_⟩
    rw [rightFactor_sum_eq_prod, leftFactor_sum_eq_prod]
    rw [Finset.prod_mul_distrib, g4] at g2
    have : Λ₀ (1 - s) * ∏ τ, GaussianGammaProductRight ℝ (ArchimedeanWhittaker.entrySums (β τ) (L τ)) (1 - s) =
        (∏ τ, ArchimedeanRankinSelberg.characterSignPow ℝ (m + 1) (L τ))⁻¹ * ((∏ τ, GaussianGammaProductLeft ℝ (ArchimedeanWhittaker.entrySums (β τ) (L τ)) (1 - s)) * (zb s * Y' s)) := by
      rw [← g2]; field_simp
    rw [mul_inv]
    linear_combination c₀⁻¹ * this
  exact ⟨⟨_, fun s => c₀⁻¹ * Λ₀ s, _, Cb, card_T β L hlen hLl, hFO.1.const_mul _, hCb, hEq2⟩, ⟨fun s => c₀⁻¹ * Λ₀ s, _, hFO.1.const_mul _, hDf, hEq2⟩⟩

end GeneralLinearForms.Proofs₂.LevelRankinSelbergEquation
