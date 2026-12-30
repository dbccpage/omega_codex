import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.AdaptedVector.Main
import Gln.AutomorphicForms.GeneralLinear.BoundedCoefficients.OneFinitePlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BoundedCoefficients_good
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.FiniteTemperedness_good

open GeneralLinearForms.Proofs₂.TorusLaurentExpansion

theorem main : ConverseTheoremPreliminaries.St_base → MirabolicExpansion.CoefficientFourierRelation → GammaMultiplicativity.LocalWhittakerFactorHasLevel → GammaMultiplicativity.GlobalIntegralFactorisation₂ → ConverseTheoremPreliminaries.WhittakerReplacementInIntegral → ClassAdmissibility.St_eM → ClassAdmissibility.ClassFiniteTranslateCombination → LocalZetaFunction.LevelIffLocalLevel → SymmetricFunctions.LocalIwasawaDecomposition₃ → RecurrencesAndSeparation.CoefficientTranslationLinearity → EisensteinSums.MirabolicCoefficientProperties → GammaMultiplicativity.UniformWhittakerSupportBound → PoincareParseval.AllPlaceFactorProperties → PoincareParseval.FinitePlaceFactorExists → PoincareParseval.UnipotentQuotientFiniteMeasure → PoincareParseval.TensorProductAdapted → PoincareParseval.St_cut → PoincareParseval.AdaptedWeightedL2Inequality → PoincareParseval.ExistsDataOffFiniteSet → PoincareParseval.St_b1 → FiniteTemperedness.LevelVectorSumOfSimpleVectors → BoundedCoefficients.LocalFunctionalEquation₂ → BoundedCoefficients.St_42 → BoundedCoefficients.St_good := by
  intro B h4 hfkl hP hwh heM hclA hlev hi hL hC hU hpc hpcF hn hten hcut hPP hda hb1 hssm hlfe h42
  intro k _ _ _ v m δ φ₀ hφ φ w κ μ hm hW hRb hFl hT hCl hF hCN σ hσ
  by_cases h0 : ∀ h, act μ w (up m.le_succ h) = 0
  · exact ⟨0, fun t κ _ => by rw [h0]; simp⟩
  push Not at h0
  obtain ⟨h₀, h0⟩ := h0
  have q0 : 0 < q v := by linarith [q_gt v]
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.SatakeParameterUniqueness₂.exUnif v
  obtain ⟨t, hl, W1, W2, W4⟩ := vec B h4 hfkl hclA hlev hL hCl hF μ (fun e => h0 (congrFun e _)) hϖ
  obtain ⟨D, W3⟩ := sp B hU hϖ hl.2.1 W1 W2
  obtain ⟨k₀, N, C, H⟩ := h42 k v m hm ϖ t (q v ^ (1 / 2 - δ)) hl (by positivity)
  obtain ⟨H1, H2⟩ := H φ₀ hφ _ W4
  have e : ∀ j : ℕ, (q v ^ (1 / 2 - δ)) ^ (2 * j) = (q v ^ (1 - 2 * δ)) ^ j := fun j => by
    rw [pow_mul, ← Real.rpow_natCast _ 2, ← Real.rpow_mul q0.le]; congr 2; push_cast; ring
  simp only [e] at H2
  obtain ⟨Δ, hΔ, u0, u1, u2, hT'⟩ := hda k m {v} hFl
  obtain ⟨W₀, s1, s2, s3⟩ := seed B h4 hC hφ
  obtain ⟨b, hb, b1⟩ := hb1 k m Δ W₀ hΔ s1 s2 s3
  obtain ⟨C', hC', hg⟩ := grow B h4 hfkl hP hwh heM hclA hlev hssm hi hpc hpcF hn hten hcut hPP hm hl W1 W2 W3 Δ hΔ (by simpa using u0) (by simpa using u1) (by simpa using u2) hb b1 k₀ N C (by positivity)
    (fun φ' hφ' c1 c2 ψ w' κ' c3 c4 => hlfe k v m hm δ ϖ φ₀ hφ φ' hφ' φ ψ w κ w' κ' μ hϖ hW hRb hT (hT' ⟨m, hm, φ', hφ'⟩ rfl c1 c2) hCl c3 hF c4 hCN) H2 h0
  exact fin B hϖ hl.2.1 W2 W3 k₀ (2 * N) C' hC' δ H1 hg σ hσ

end GeneralLinearForms.Proofs₂.BoundedCoefficients_good
