import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalFunctionalEquation.TruncatedCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalGammaSeriesOrders
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore

theorem main : AdelicAnalysis.St_bas → NumberFieldPlaces.St_q1 → ZetaIntegralSeriesExpansion → AdelicAnalysis.St_cmp → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → SeriesQuotientWithOrders := by
  intro _ _ hgs3 _ _ _ _ _ _ _ _ k _ _ _ _ v μ _ f o c φ hCl hg hG
  obtain ⟨P, Q, hP, hQ, ho, hZ⟩ := hg μ
  obtain ⟨hcf, -, -⟩ := id hCl
  obtain ⟨g, hgne⟩ : ∃ g, φ g ≠ 0 := by
    by_contra h; push Not at h; exact hcf.ne (funext h)
  obtain ⟨R, ⟨σ, hσ⟩, hR⟩ := ((hZ φ hCl).and (hgs3 k v μ f c φ hG hCl)).exists
  refine ⟨P, Q, max σ (((f.n : ℝ) + 1) / 2), hP, hQ, ho, fun s hs => ?_⟩
  have a1 := ((hR s g (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hs))).mul_left (Q.eval (qs v s))).mul_right (φ g)⁻¹
  rw [hσ s (lt_of_le_of_lt (le_max_left _ _) hs) g] at a1
  have e1 : (fun e : ℤ => Q.eval (qs v s) * (qe v f.n s e * c e * φ g) * (φ g)⁻¹) = fun e => Q.eval (qs v s) * (qe v f.n s e * c e) := by
    funext e; field_simp
  have e2 : P.eval (qs v s) * φ g * (φ g)⁻¹ = P.eval (qs v s) := by field_simp
  rw [e1, e2] at a1
  exact a1

end GeneralLinearForms.Proofs₂.LocalGammaSeriesOrders
