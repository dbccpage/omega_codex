import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalFunctionalEquation.TruncatedCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalGammaEigenvalue
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore

theorem main : AdelicAnalysis.St_bas → St_chr → St_ball → LevelIffLocalLevel → St_ser → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → ZetaIntegralSeriesExpansion := by
  intro _ hchr hball hlevj hser _ _ _ _ _ _ _ _ k _ _ _ _ v μ _ f c φ hG hCl
  obtain ⟨hcf, -, M₁, -, hLev₁⟩ := id hCl
  obtain ⟨Cb, hCb⟩ := hcf.bdd
  have hLv : Lev {v} M₁ φ := fun y g hy => hLev₁ y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
  have hLj := (hlevj k v f.n M₁ φ).1 hLv
  have ht0 : pv v M₁.val ≠ 0 := (M₁.isUnit.map (pv v)).ne_zero
  obtain ⟨ρ, hρ⟩ := hchr k v
  filter_upwards [hG.2 φ hCl, eventually_gt_atTop (0 : ℝ)] with R hR hR0 s g hs
  have hT : TruncatedTraceCharacter₂ v f.n R ∈ TsF (v.adicCompletion k) f.n := by
    rw [ballChar_eq_indicatorChar]; exact (hball k v f.n _ ρ 1 R hρ (by simp) hR0).1
  have h := (hser k v f.n μ (G k f.n) (finitePlaceEmbedding v) φ (pv v M₁.val) Cb ht0 hLj hCb _ hT).2 s g hs
  have e1 : (fun e : ℤ => exp (-(s - (f.n + 1) / 2) * e * Real.log (q v)) * LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R)) φ g) = fun e => qe v f.n s e * c e * φ g := by
    funext e; rw [hR e g]; unfold qe; ring
  rw [e1] at h
  exact h

end GeneralLinearForms.Proofs₂.LocalGammaEigenvalue
