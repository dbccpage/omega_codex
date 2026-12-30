import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.StabiliserSection
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def SplitOrbitalJointIntegrable : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QS G) (ω : Q.x.Kˣ →* ℂˣ)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → ∀ j : ℕ, r' + 1 ≤ j → j < m + 1 →
  ∀ g₁ g₂ : Q.x.G (r' + 1),
    Integrable (fun q => Q.FactoredOrbitalIntegrand (m + 1) (r' + 1) j Φ g₁.val g₂.val q.1 q.2)
      ((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Q.FactoredOrbitalMeasure (m + 1) (r' + 1) j))

def SplitJointIntegrableAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitOrbitalJointIntegrable (F := F) (k := k)
def SplitStepZeroOfJointIntegrable : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitOrbitalIntegrable (F := F) (k := k) → SplitOrbitalJointIntegrable (F := F) (k := k) → SplitFactoredStepZero (F := F) (k := k)
def SplitStepPosOfJointIntegrable : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], SplitOrbitalIntegrable (F := F) (k := k) → SplitOrbitalJointIntegrable (F := F) (k := k) → SplitFactoredStepPos (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
