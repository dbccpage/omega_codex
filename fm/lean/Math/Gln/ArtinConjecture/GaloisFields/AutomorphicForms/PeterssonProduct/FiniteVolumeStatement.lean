import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part22
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.IntegrabilityFiniteVolume
import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.Assembly
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.WeilIntegration.Main
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate Pointwise
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.PtR2
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.AutomorphicHeckeAnalysis.Cd ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding

def SameCen {k : Fld} [NumberField k] {N : ℕ} (φ ψ : RamanujanSelberg.G k N → ℂ) : Prop :=
  ∀ z : (RamanujanSelberg.Ad k)ˣ, ∃ c : ℂ, ∀ x, φ (RamanujanSelberg.blockScalarDiagonal N z * x) = c * φ x ∧ ψ (RamanujanSelberg.blockScalarDiagonal N z * x) = c * ψ x

def PeterssonNormNeZero : Prop := ArtinGalois.AutomorphicHeckeAnalysis.PiB.FinVolB → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) (φ : RamanujanSelberg.G k N → ℂ), 0 < N →
  RamanujanSelberg.IsCuspForm φ → peterssonProduct g φ φ ≠ 0

def PeterssonOrthogonalOfSatakeNe : Prop := ArtinGalois.AutomorphicHeckeAnalysis.PiB.FinVolB → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) (Sg : Finset (RamanujanSelberg.Pl k))
  (φ ψ : RamanujanSelberg.G k N → ℂ) (a b : RamanujanSelberg.Pl k → Multiset ℂ), 0 < N → RamanujanSelberg.IsCuspForm φ → RamanujanSelberg.IsCuspForm ψ →
  (∀ w ∉ Sg, RamanujanSelberg.Sat w φ (a w)) → (∀ w ∉ Sg, RamanujanSelberg.Sat w ψ (b w)) → (∃ w ∉ Sg, a w ≠ b w) → SameCen φ ψ → peterssonProduct g φ ψ = 0

def PeterssonRightInvariant : Prop := ArtinGalois.AutomorphicHeckeAnalysis.PiB.FinVolB → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) (φ ψ : RamanujanSelberg.G k N → ℂ),
  0 < N → RamanujanSelberg.IsCuspForm φ → RamanujanSelberg.IsCuspForm ψ → SameCen φ ψ → ∀ t : RamanujanSelberg.G k N,
  peterssonProduct g (fun x => φ (x * t)) (fun x => ψ (x * t)) = peterssonProduct g φ ψ

end ArtinGalois.AutomorphicHeckeAnalysis.PtR2
