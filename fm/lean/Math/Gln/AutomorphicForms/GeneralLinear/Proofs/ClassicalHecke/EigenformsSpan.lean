import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.MaassToAdelicForms
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ElementarySymmetricMultisets
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.JointEigenfunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeEigenformsSpan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan

theorem main : ConverseTheoremPreliminaries.St_base → SmoothVectors₃.AllRightTranslationProperties → ConverseTheoremPreliminaries.SliceMeasureIntegration → ConverseTheoremPreliminaries.ConvolutionPairingAdjoint → ConverseTheoremPreliminaries.JointEigenvectorsSpan → ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute → ConverseTheoremPreliminaries.HeckeOperatorTranspose → IwahoriForms.ExistsMultisetWithEsymm → KernelsHeckeCharacters.JointHeckeEigenformExists → ClassicalHecke.HeckeEigenformsSpanFiniteDim := by
  intro hb _ hslz hsa hje hcm had _ _ k _ _ _ m h M E hfd hMd hVM hE
  have B := hb.bas k
  have C := hb.cmp k m
  have hcos := hb.cos
  have := (hslz k m h).1
  have H : Hy E M := ⟨hVM, fun φ hφ z => (hE φ hφ).1 z, fun φ hφ => (hE φ hφ).2⟩
  obtain ⟨b, hbf⟩ := ex_form E
  have hspan := hje E b {T | IsCentralTranslation E T ∨ IsHeckeOperator₂ E M T} (fun x hx => pos H h hsa x (by rw [← hbf]; exact hx))
    (by
      rintro S (hS | hS) T (hT | hT)
      · exact commute_centralTranslation_centralTranslation hS hT
      · exact commute_centralTranslation_heckeOperator hS hT
      · exact (commute_centralTranslation_heckeOperator hT hS).symm
      · exact commute_heckeOperator_heckeOperator H B C hcos hcm hS hT)
    (by
      rintro T (hT | hT)
      · obtain ⟨S, hS, S', hS', e⟩ := adj_z H h hsa hT
        exact ⟨S, Or.inl hS, S', Or.inl hS', fun x y => by rw [hbf, hbf]; exact e x y⟩
      · obtain ⟨S, hS, S', hS', e⟩ := adj_h H h B C hcos had hT
        exact ⟨S, Or.inl hS, S', Or.inr hS', fun x y => by rw [hbf, hbf]; exact e x y⟩)
  intro φ hφ
  have h1 : (⟨φ, hφ⟩ : E) ∈ Submodule.span ℂ {x : E | ∀ T ∈ {T | IsCentralTranslation E T ∨ IsHeckeOperator₂ E M T}, ∃ c : ℂ, T x = c • x} :=
    hspan ▸ Submodule.mem_top
  have h2 : Submodule.span ℂ {x : E | ∀ T ∈ {T | IsCentralTranslation E T ∨ IsHeckeOperator₂ E M T}, ∃ c : ℂ, T x = c • x} ≤
      (Submodule.span ℂ {φ | φ ∈ E ∧ IsCuspForm (⇑φ : G k m → ℂ) ∧ ∀ u, ‖pv u M.val‖ = 1 → ∃ a, Sat u (⇑φ : G k m → ℂ) a}).comap E.subtype := by
    refine Submodule.span_le.2 fun x hx => ?_
    show x.1 ∈ Submodule.span ℂ {φ | φ ∈ E ∧ IsCuspForm (⇑φ : G k m → ℂ) ∧ ∀ u, ‖pv u M.val‖ = 1 → ∃ a, Sat u (⇑φ : G k m → ℂ) a}
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    have hcusp : IsCuspForm (⇑x.1) := by
      refine (hb.cusp k m x.1).2 x.1.continuous (hVM _ x.2).1 (fun z => ?_) ⟨‖x.1‖, x.1.norm_coe_le_norm⟩
        fun h0 => hx0 (Subtype.ext (DFunLike.coe_injective h0))
      obtain ⟨T, hT⟩ := exZ H z
      obtain ⟨c, hc⟩ := hx T (Or.inl ⟨z, hT⟩)
      refine ⟨c, fun g => ?_⟩
      have e : (T x).1 g = c * x.1 g := by rw [hc]; rfl
      rw [hT, rightTranslate_apply₅] at e
      rw [GeneralLinearForms.Proofs₂.TwistCentralCharacter.scalarMatrix_comm₃]; exact e
    exact Submodule.subset_span ⟨x.2, hcusp, fun u hu => sat H B C hcos hcm x hx0 hx u hu⟩
  exact h2 h1

end GeneralLinearForms.Proofs₂.HeckeEigenformsSpan
