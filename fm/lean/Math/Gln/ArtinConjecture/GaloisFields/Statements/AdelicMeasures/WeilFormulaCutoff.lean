import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.GlobalUnfolding
import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.Unimodularity
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.StandardConjugation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Wl
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St
def WeilCut : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) (μ : Measure G) (ν : Measure H), IsClosed (H : Set G) →
  μ.IsHaarMeasure → ν.IsHaarMeasure → ν.IsInvInvariant → ∃ β : G → ℝ, Continuous β ∧ (∀ g, 0 ≤ β g) ∧
    (∀ g, ∫⁻ h : H, ENNReal.ofReal (β (h * g)) ∂ν = 1) ∧
    (∀ K : Set G, IsCompact K → IsCompact (closure {g | β g ≠ 0 ∧ ∃ h : H, ∃ x ∈ K, g = h * x})) ∧
    (∀ f : G → ENNReal, Measurable f → ∫⁻ g, f g ∂μ = ∫⁻ g, ENNReal.ofReal (β g) * ∫⁻ h : H, f (h * g) ∂ν ∂μ) ∧
    ∀ f : G → ℂ, Integrable f μ → Integrable (fun g => (β g : ℂ) * ∫ h : H, f (h * g) ∂ν) μ ∧
      ∫ g, f g ∂μ = ∫ g, (β g : ℂ) * ∫ h : H, f (h * g) ∂ν ∂μ
def FixIso : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ),
  ∃ ι : RamanujanSelberg.G (maximalRealSubfield k) N →* RamanujanSelberg.G k N, Topology.IsClosedEmbedding ι ∧ (∀ x, g.bar x = x ↔ x ∈ ι.range) ∧
    (∀ γ : GL (Fin N) (maximalRealSubfield k), ι (Matrix.GeneralLinearGroup.map (algebraMap _ _) γ) =
      Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) (Matrix.GeneralLinearGroup.map (algebraMap _ k) γ)) ∧
    ∃ j : RamanujanSelberg.Ad (maximalRealSubfield k) →+* RamanujanSelberg.Ad k, Continuous j ∧ ∀ x, ι x = Matrix.GeneralLinearGroup.map j x
def WeilFormulaCutoffClaim : Prop := WeilCut
def FixedGroupIsoOfStandardConjugation : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → FixIso
end ArtinGalois.AutomorphicHeckeAnalysis.Wl
