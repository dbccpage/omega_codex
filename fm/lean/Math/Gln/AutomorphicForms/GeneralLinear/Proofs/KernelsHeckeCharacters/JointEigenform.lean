import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ElementarySymmetricMultisets
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.JointEigenfunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelJointEigenform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan

theorem main : ConverseTheoremPreliminaries.St_base → SmoothVectors₃.AllRightTranslationProperties → ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute → LocalZetaFunction.CommutingJointEigenvector → IwahoriForms.ExistsMultisetWithEsymm → KernelsHeckeCharacters.JointHeckeEigenformExists := by
  intro hb _ hcm hjev _ k _ _ _ m h M E hfd hne hMd hVM hE
  have B := hb.bas k
  have C := hb.cmp k m
  have hcos := hb.cos
  have H : Hy E M := ⟨hVM, fun φ hφ z => (hE φ hφ).1 z, fun φ hφ => (hE φ hφ).2⟩
  haveI : Nontrivial E := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨x, hx0, c, hc⟩ := hjev E {T : Module.End ℂ E // IsCentralTranslation E T ∨ IsHeckeOperator₂ E M T} (fun T => T.1) (by
    rintro ⟨S, hS | hS⟩ ⟨T, hT | hT⟩
    · exact commute_centralTranslation_centralTranslation hS hT
    · exact commute_centralTranslation_heckeOperator hS hT
    · exact (commute_centralTranslation_heckeOperator hT hS).symm
    · exact commute_heckeOperator_heckeOperator H B C hcos hcm hS hT)
  have hx : ∀ T : Module.End ℂ E, IsCentralTranslation E T ∨ IsHeckeOperator₂ E M T → ∃ c : ℂ, T x = c • x := fun T hT => ⟨c ⟨T, hT⟩, hc ⟨T, hT⟩⟩
  refine ⟨x.1, x.2, ?_, fun u hu => sat H B C hcos hcm x hx0 hx u hu⟩
  refine (hb.cusp k m x.1).2 x.1.continuous (hVM _ x.2).1 (fun z => ?_) ⟨‖x.1‖, x.1.norm_coe_le_norm⟩
    fun h0 => hx0 (Subtype.ext (DFunLike.coe_injective h0))
  obtain ⟨T, hT⟩ := exZ H z
  obtain ⟨c, hc⟩ := hx T (Or.inl ⟨z, hT⟩)
  refine ⟨c, fun g => ?_⟩
  have e : (T x).1 g = c * x.1 g := by rw [hc]; rfl
  rw [hT, rightTranslate_apply₅] at e
  rw [GeneralLinearForms.Proofs₂.TwistCentralCharacter.scalarMatrix_comm₃]; exact e

end GeneralLinearForms.Proofs₂.KernelJointEigenform
