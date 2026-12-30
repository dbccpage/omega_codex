import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.OrbitParametrisation
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def CoreIntSt : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QL G) (ω : Q.x.Kˣ →* ℂˣ)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → ∀ j : ℕ, r' + 1 < j → j + (r' + 1) ≤ m + 1 →
  ∀ g : Q.x.G (r' + 1),
    Integrable (fun q : Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K) =>
      Φ (Q.act (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) j))
        (Q.uP (m + 1) (r' + 1) j q.1 * Q.nCol (m + 1) (r' + 1) j q.2 * Q.ul (m + 1) g.val)) *
        conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) j q.1)))
      ((Q.muJ (m + 1) (r' + 1) j).prod (Measure.pi fun _ => Q.Dx.dx))

def YCoreInt : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], CoreIntSt (F := F) (k := k)
def InertTwoSectionsOfOrbitIntegrable : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertOrbitalJointIntegrable (F := F) (k := k) → CoreIntSt (F := F) (k := k) → InertOrbitTwoSections (F := F) (k := k)
def InertStepZeroOfOrbitIntegrable : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertOrbitalIntegrable (F := F) (k := k) → InertOrbitalJointIntegrable (F := F) (k := k) → CoreIntSt (F := F) (k := k) → InertOrbitTwoSections (F := F) (k := k) →
  InertFactoredStepZero (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
