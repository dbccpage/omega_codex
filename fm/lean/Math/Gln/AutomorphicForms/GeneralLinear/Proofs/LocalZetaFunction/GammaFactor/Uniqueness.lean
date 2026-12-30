import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.PoleOrders.Part03

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalGammaUniqueness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.LocalZetaPolynomialZeros

theorem main : AdelicAnalysis.St_bas → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → AdelicAnalysis.St_cmp → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → OrdersUnique := by
  intro _ hq1 hlcF _ _ _ _ _ _ _ k _ _ _ _ v f o o' φ hCl hg hg' z hz
  obtain ⟨μ, iμ⟩ := (hlcF k v).2.1
  obtain ⟨P, Q, hP, hQ, ho, hZ⟩ := hg μ
  obtain ⟨P', Q', hP', hQ', ho', hZ'⟩ := hg' μ
  obtain ⟨hcf, -, -⟩ := id hCl
  obtain ⟨g, hgne⟩ : ∃ g, φ g ≠ 0 := by
    by_contra h; push Not at h; exact hcf.ne (funext h)
  obtain ⟨R, ⟨σ, hσ⟩, ⟨σ', hσ'⟩⟩ := ((hZ φ hCl).and (hZ' φ hCl)).exists
  have hq : 1 < q v := by have := (hq1 k).1 v; linarith
  have hid : Q' * P - Q * P' = 0 := by
    refine polynomial_eq_zero_of_eval_halfPlane hq _ (max σ σ') fun s hs => ?_
    have a1 := hσ s (lt_of_le_of_lt (le_max_left _ _) hs) g
    have a2 := hσ' s (lt_of_le_of_lt (le_max_right _ _) hs) g
    simp only [Polynomial.eval_sub, Polynomial.eval_mul]
    apply mul_right_cancel₀ hgne
    linear_combination (Q.eval (qs v s)) * a2 - (Q'.eval (qs v s)) * a1
  have hid' : Q' * P = Q * P' := sub_eq_zero.1 hid
  have m1 := Polynomial.rootMultiplicity_mul (x := z⁻¹) (mul_ne_zero hQ' hP)
  have m2 := Polynomial.rootMultiplicity_mul (x := z⁻¹) (mul_ne_zero hQ hP')
  rw [hid'] at m1
  rw [ho z hz, ho' z hz]
  omega

end GeneralLinearForms.Proofs₂.LocalGammaUniqueness
