import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalFunctionalEquation.TruncatedCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaPolynomialZeros
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore

theorem polynomial_eq_zero_of_eval_halfPlane {k : Type} [Field k] [NumberField k] {v : Pl k} (hq : 1 < q v) (p : ℂ[X]) (σ : ℝ) (h : ∀ s : ℂ, σ < s.re → p.eval (qs v s) = 0) : p = 0 :=
  numerator_eq_zero_of_rationalRepresentation_zero (n := 0) (Q := 1) hq ⟨one_ne_zero, σ, fun s hs => by rw [h s hs]; simp [hasSum_zero]⟩

theorem main : AdelicAnalysis.St_bas → NumberFieldPlaces.St_q1 → EigenformClassNonempty → LocalZetaFunction.St_gs1 → LocalZetaFunction.EigenvaluesScalarOnClass → CoefficientSeriesRational → SeriesQuotientWithOrders → AdelicAnalysis.St_cmp → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → RationalFunctionPoleLocation := by
  intro _ hq1 hclne hgs1 hgs2 hgrat hgso _ hlcF _ _ _ _ _ _ k _ _ _ _ v f o hf hg z hz hoz
  obtain ⟨μ, iμ⟩ := (hlcF k v).2.1
  obtain ⟨φ₀, hφ₀⟩ := hclne k f hf
  obtain ⟨ψ₀, c, hψ₀, hev⟩ := hgs1 k v μ f φ₀ hφ₀
  have hG := hgs2 k v μ f ψ₀ c hψ₀ hev
  obtain ⟨P, Q, σ, hP, hQ, ho, hS⟩ := hgso k v μ f o c φ₀ hφ₀ hg hG
  obtain ⟨P₂, Q₂, σ₂, hQ₂, -, hray, hS₂⟩ := hgrat k v μ f c φ₀ hG hφ₀
  have hq : 1 < q v := by have := (hq1 k).1 v; linarith
  have hid : Q₂ * P - Q * P₂ = 0 := by
    refine polynomial_eq_zero_of_eval_halfPlane hq _ (max σ σ₂) fun s hs => ?_
    have a1 := (hS s (lt_of_le_of_lt (le_max_left _ _) hs)).mul_left (Q₂.eval (qs v s))
    have a2 := (hS₂ s (lt_of_le_of_lt (le_max_right _ _) hs)).mul_left (Q.eval (qs v s))
    have e1 : (fun e : ℤ => Q₂.eval (qs v s) * (Q.eval (qs v s) * (qe v f.n s e * c e))) = fun e => Q.eval (qs v s) * (Q₂.eval (qs v s) * (qe v f.n s e * c e)) := by
      funext e; ring
    rw [e1] at a1
    have := a1.unique a2
    simp only [Polynomial.eval_sub, Polynomial.eval_mul]
    linear_combination this
  have hid' : Q₂ * P = Q * P₂ := sub_eq_zero.1 hid
  by_contra hn
  have h0 : Q₂.rootMultiplicity z⁻¹ = 0 := Polynomial.rootMultiplicity_eq_zero (hray z hz hn)
  have hne : Q₂ * P ≠ 0 := mul_ne_zero hQ₂ hP
  have m1 := Polynomial.rootMultiplicity_mul (x := z⁻¹) hne
  have m2 := Polynomial.rootMultiplicity_mul (x := z⁻¹) (hid' ▸ hne)
  rw [hid'] at m1
  rw [ho z hz] at hoz
  omega

end GeneralLinearForms.Proofs₂.LocalZetaPolynomialZeros
