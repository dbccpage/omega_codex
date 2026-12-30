import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UniformBounds.StripHolomorphy
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.WhittakerBounds.General

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniformVerticalStripBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.Proofs₂.ComplexGammaFactorComparison

theorem main : ArchimedeanWhittaker.St_wf → JacquetFunctionals.SmoothNormPolynomialGrowth → ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay → IwasawaDecompositionBounds₂ → PrincipalSeriesWeakEquation₂ → St_P5 → TorusBoundForBlockLists → NearCentreMajorantRight → NearCentreMajorantLeft → ReciprocalGammaGrowthInStrips → IntegralHolomorphicUnderMajorant → SmallExponentBlockContinuation := by
  intro hwf hk3 heb _ hggI hP5 htpl hucR hucL hrgb hinh μ hμ r ν hν X p hX f hf hU1 hU2
  obtain ⟨ε₁, hε₁, A₁, hu1⟩ := hU1
  obtain ⟨ε₂, hε₂, A₂, hu2⟩ := hU2
  have hW' : IsWhittakerTypeWithGauges (-1) (Wf μ (-1) X f) := (hwf ℝ μ r (-1) hμ (by simp) X).1 f hf
  refine ⟨min ε₁ ε₂ / 4, by positivity, fun L u hL hLs hLp hu f₀ hf₀ => ?_⟩
  have hlen : (bL L).length = r + 1 := by rw [GeneralLinearForms.Proofs₂.BlockListTorusBound.length_pairBlockList]; exact hL
  have hW : IsWhittakerTypeWithGauges 1 (Wf μ 1 (bL L) f₀) := (hwf ℝ μ (r + 1) 1 hμ one_ne_zero (bL L)).1 f₀ hf₀
  have hGG := (hggI ℝ μ hμ (r + 1) (bL L) hlen f₀ hf₀).2 1 one_ne_zero
  obtain ⟨H, σ₀, hBS, hP⟩ := hP5 ℝ μ hμ (r + 1) r (Nat.lt_succ_self r) ν hν (bL L) X _ hlen hX hW hGG f hf
  obtain ⟨e, he, hTp⟩ := htpl μ hμ (r + 1) L (min ε₁ ε₂ / 4) (by positivity) hL.symm hLs hLp
  have hTB : HasTorusBound e (Wf μ 1 (bL L) f₀) := by
    intro N
    obtain ⟨K, C, hC⟩ := hTp N
    obtain ⟨A, r', hk⟩ := hk3 ℝ (r + 1) (bL L) 0 K
    obtain ⟨B, hB⟩ := (hk (bL L) (fun i _ => ⟨rfl, by simp⟩) f₀ hf₀).1
    exact ⟨C * B, fun y t o hy ho => hC f₀ hf₀ B hB y t o hy ho⟩
  have he1 : ∀ k, |e k| < ε₁ / 4 := fun k => lt_of_lt_of_le (he k) (by have := min_le_left ε₁ ε₂; linarith)
  have he2 : ∀ k, |e k| < ε₂ / 4 := fun k => lt_of_lt_of_le (he k) (by have := min_le_right ε₁ ε₂; linarith)
  have MR := hucR μ hμ r ν hν _ _ e ε₁ A₁ hW.1 hW'.1 hTB hε₁ he1 hu1
  have ML := hucL μ hμ r ν hν _ _ e ε₂ A₂ hW.1 hW'.1 hTB hε₂ he2 hu2
  set W := Wf μ 1 (bL L) f₀ with hWd
  set W' := Wf μ (-1) X f with hWd'
  have SR : ∀ a b : ℝ, 1 / 2 - ε₁ / 4 < a → DifferentiableOn ℂ (ze μ ν r.le_succ W W') {s | a < s.re ∧ s.re < b} ∧ ∃ C, ∀ s : ℂ, a < s.re → s.re < b → ‖ze μ ν r.le_succ W W' s‖ ≤ C := by
    intro a b ha
    obtain ⟨G, hG, hb⟩ := MR a b ha
    exact stripR hinh μ hμ.1 ν hν W W' hW.1 hW'.1 a b G hG hb
  have SL : ∀ a b : ℝ, b < 1 / 2 + ε₂ / 4 → DifferentiableOn ℂ (zd μ ν W W') {s | a < s.re ∧ s.re < b} ∧ ∃ C, ∀ s : ℂ, a < s.re → s.re < b → ‖zd μ ν W W' s‖ ≤ C := by
    intro a b hb'
    obtain ⟨G, hG, hb⟩ := ML a b hb'
    exact stripL hinh μ hμ.1 ν hν W W' hW.1 hW'.1 a b G hG hb
  have dze : DifferentiableOn ℂ (ze μ ν r.le_succ W W') {s | 1 / 2 - ε₁ / 4 < s.re} := by
    intro s hs
    have hs' : 1 / 2 - ε₁ / 4 < s.re := hs
    have h := (SR ((1 / 2 - ε₁ / 4 + s.re) / 2) (s.re + 1) (by linarith)).1
    exact (h.differentiableAt (((hpR _).inter (hpL _)).mem_nhds ⟨by show _ < s.re; linarith, by show s.re < _; linarith⟩)).differentiableWithinAt
  have dzd : DifferentiableOn ℂ (zd μ ν W W') {s | s.re < 1 / 2 + ε₂ / 4} := by
    intro s hs
    have hs' : s.re < 1 / 2 + ε₂ / 4 := hs
    have h := (SL (s.re - 1) ((1 / 2 + ε₂ / 4 + s.re) / 2) (by linarith)).1
    exact (h.differentiableAt (((hpR _).inter (hpL _)).mem_nhds ⟨by show _ < s.re; linarith, by show s.re < _; linarith⟩)).differentiableWithinAt
  obtain ⟨dEL, dER, -⟩ := heb ℝ (entrySums (bL L) X)
  obtain ⟨E, dE, eR, eL⟩ := exists_entire_eq_on_halfPlanes (1 / 2 - ε₁ / 4) (1 / 2 + ε₂ / 4) σ₀ (by linarith) (by linarith) (ze μ ν r.le_succ W W') (zd μ ν W W') H (GaussianGammaProductLeft ℝ (entrySums (bL L) X)) (GaussianGammaProductRight ℝ (entrySums (bL L) X))
    (rg (lR (tR L p))) (fun s => rg (lR (dualParameter (tR L p))) (1 - s)) (characterSignPow ℝ (r + 1) X) u dze dzd hBS.1 dEL dER (drg _) ((drg _).comp (differentiable_const _ |>.sub differentiable_id))
    (fun s hs => (hP s hs).2.1) (fun s hs => (hP s hs).2.2.2.2) hu (countable_zeros_leftFactor_real _)
  refine ⟨E, 1 / 2, dE, fun a b => ?_, fun s hs => ⟨(eR s (by linarith)).symm, ?_⟩⟩
  · obtain ⟨Cz1, hz1⟩ := (SR ((1 / 2 - ε₁ / 4 + 1 / 2) / 2) (max b 1 + 1) (by linarith)).2
    obtain ⟨Cz2, hz2⟩ := (SL (min a 0 - 1) ((1 / 2 + ε₂ / 4 + 1 / 2) / 2) (by linarith)).2
    obtain ⟨R1, hR1⟩ := msb (lR (tR L p))
    obtain ⟨R2, hR2⟩ := msb (lR (dualParameter (tR L p)))
    obtain ⟨C1, c1, hc1⟩ := hrgb _ R1 a b
    obtain ⟨C2, c2, hc2⟩ := hrgb _ R2 (1 - b) (1 - a)
    refine ⟨|Cz1| * |C1| + |Cz2| * ‖characterSignPow ℝ (r + 1) X‖ * ‖u‖ * |C2|, max c1 c2, fun s hs1 hs2 => ?_⟩
    have hexp1 : Real.exp (c1 * |s.im|) ≤ Real.exp (max c1 c2 * |s.im|) := Real.exp_le_exp.mpr (by gcongr; exact le_max_left _ _)
    have hexp2 : Real.exp (c2 * |s.im|) ≤ Real.exp (max c1 c2 * |s.im|) := Real.exp_le_exp.mpr (by gcongr; exact le_max_right _ _)
    have hpos : 0 < Real.exp (max c1 c2 * |s.im|) := Real.exp_pos _
    rcases le_or_gt (1 / 2) s.re with h | h
    · rw [eR s (by linarith), norm_mul]
      have b1 := le_trans (hz1 s (by linarith) (by have := le_max_left b 1; linarith)) (le_abs_self _)
      have b2 : ‖rg (lR (tR L p)) s‖ ≤ |C1| * Real.exp (max c1 c2 * |s.im|) := by
        refine le_trans (hc1 _ s rfl hR1 hs1 hs2) ?_
        calc C1 * Real.exp (c1 * |s.im|) ≤ |C1| * Real.exp (c1 * |s.im|) := by gcongr; exact le_abs_self _
          _ ≤ _ := by gcongr
      have q : 0 ≤ |Cz2| * ‖characterSignPow ℝ (r + 1) X‖ * ‖u‖ * |C2| := by positivity
      calc _ ≤ |Cz1| * (|C1| * Real.exp (max c1 c2 * |s.im|)) := by gcongr
        _ ≤ _ := by nlinarith
    · rw [eL s (by linarith), norm_mul, norm_mul, norm_mul]
      have b1 := le_trans (hz2 s (by have := min_le_left a 0; linarith) (by linarith)) (le_abs_self _)
      have b2 : ‖rg (lR (dualParameter (tR L p))) (1 - s)‖ ≤ |C2| * Real.exp (max c1 c2 * |s.im|) := by
        have h0 := hc2 _ (1 - s) rfl hR2 (by simp; linarith) (by simp; linarith)
        have him : |(1 - s).im| = |s.im| := by simp
        rw [him] at h0
        refine le_trans h0 ?_
        calc C2 * Real.exp (c2 * |s.im|) ≤ |C2| * Real.exp (c2 * |s.im|) := by gcongr; exact le_abs_self _
          _ ≤ _ := by gcongr
      have q : 0 ≤ |Cz1| * |C1| := by positivity
      calc _ ≤ |Cz2| * ‖characterSignPow ℝ (r + 1) X‖ * ‖u‖ * (|C2| * Real.exp (max c1 c2 * |s.im|)) := by gcongr
        _ ≤ _ := by nlinarith
  · have := eL (-s) (by rw [neg_re]; linarith)
    rw [this]
    congr 2; ring

end GeneralLinearForms.Proofs₂.UniformVerticalStripBound
