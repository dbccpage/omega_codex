import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SpectralTheory.HeckeStability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassHeckeStableSpace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def co : AdelicBoundedContinuous k n →ₗ[ℂ] (G k n → ℂ) where
  toFun φ := ⇑φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem main : ConverseTheoremPreliminaries.St_base → SmoothVectors₃.AllRightTranslationProperties → SymmetricFunctions.St_cos → ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute → BoundedLevelSubspaceStable := by
  intro hb hR hc hcm k _ _ _ n M P _ hS
  have R := hR k n
  obtain ⟨V, -, hV⟩ := GeneralLinearForms.Proofs₂.ConvolutionSpectralDecomposition.linear_levelSubspace_condition (k := k) (m := n) hb.avg M
  have hE : ∀ φ, φ ∈ V ⊓ P.comap co ↔ IsBoundedCuspidalOfLevel M φ ∧ (⇑φ : G k n → ℂ) ∈ P := fun φ => by
    rw [Submodule.mem_inf, hV, Submodule.mem_comap]; rfl
  refine ⟨V ⊓ P.comap co, hE, fun φ hφ => ?_⟩
  obtain ⟨h1, h2⟩ := (hE φ).1 hφ
  refine ⟨fun z => (hE _).2 ⟨GeneralLinearForms.Proofs₂.ConvolutionSpectralDecomposition.vm_rightTranslate_dia R h1 z, ?_⟩, fun v ϖ hM hϖ i hi => ?_⟩
  · have e1 : ⇑(RankinSelbergDefinitions.RightTranslationOperator₂ (blockScalarDiagonal n z) φ) = fun g => φ (g * blockScalarDiagonal n z) := funext fun g => R.app _ g φ
    rw [e1]; exact (hS _ h2).1 z
  · obtain ⟨ψ, e, hψ⟩ := GeneralLinearForms.Proofs₂.ConvolutionSpectralDecomposition.exists_coe_eq_hecke_and_vm hb.avg hc hcm (hb.bas k) (hb.cmp k n) R h1 v ϖ hM hϖ i hi
    refine ⟨ψ, (hE ψ).2 ⟨hψ, ?_⟩, e⟩
    rw [e]
    have hf := GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace.orb_fin hc v i ϖ hϖ hi
    have : hecke v (blockScalarDiagonal i ϖ) φ = ∑ t ∈ hf.toFinset, fun g => φ (g * finitePlaceEmbedding v t.out) := by
      funext g
      rw [hecke, finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun t _ => (hS _ h2).2 v _ hM

end GeneralLinearForms.Proofs₂.MaassHeckeStableSpace
