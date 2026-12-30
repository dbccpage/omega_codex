import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.LatticeGrowth
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.UnitaryCentralCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def InertOrbitalJointIntegrable : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QL G) (ω : Q.x.Kˣ →* ℂˣ)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → ∀ j : ℕ, r' + 1 ≤ j → j < m + 1 →
  ∀ g : Q.x.G (r' + 1),
    Integrable (fun q : (Tri (j + (r' + 1) - (m + 1) + 1) → Q.y.K) × ((Fin (j - (r' + 1)) × Fin (r' + 1) → Q.y.K) ×
        ((TYd (m + 1) (r' + 1) j → Q.y.K) × ((TYk (m + 1) (r' + 1) j → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - j - 1) → Q.x.K)))) =>
      Φ (Q.act (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) j)) (Q.stabiliserQuotientSection (m + 1) (r' + 1) j q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 *
        Q.ul (m + 1) (Q.upperLeftEmbed (j + (r' + 1) - (m + 1) + 1) (r' + 1) (Q.unipotentQuotientRepresentative q.1) * g.val))) *
        conj (Q.inertSuperdiagonalCharacter (Q.stabiliserQuotientSection (m + 1) (r' + 1) j q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) * conj (Q.inertBaseUnipotentCharacter q.1))
      ((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod
        ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx)))))

def InertJointIntegrableAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], InertOrbitalJointIntegrable (F := F) (k := k)
def InertStepZeroOfJointIntegrable : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertOrbitalIntegrable (F := F) (k := k) → InertOrbitalJointIntegrable (F := F) (k := k) → InertFactoredStepZero (F := F) (k := k)
def InertStepPosOfJointIntegrable : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertOrbitalIntegrable (F := F) (k := k) → InertOrbitalJointIntegrable (F := F) (k := k) → InertFactoredStepPos (F := F) (k := k)
def InertUnfoldingOfDoublingIteration : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertOrbitalIterationDoubling (F := F) (k := k) → InertZetaUnfolding (F := F) (k := k) → InertLatticeAverageFubini (F := F) (k := k) → InertUnfoldingQuadraticLatticeGrowth (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
