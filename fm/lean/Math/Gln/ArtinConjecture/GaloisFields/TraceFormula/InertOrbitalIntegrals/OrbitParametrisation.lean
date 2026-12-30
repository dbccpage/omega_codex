import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.JointIntegrability
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

namespace QL
variable {G : Glob F k} (Q : QL G)
abbrev SectionCoordinates (n r j : ℕ) : Type :=
  (Fin (j - r) × Fin r → Q.y.K) × ((TYd n r j → Q.y.K) × ((TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)))
def muJ (n r j : ℕ) : Measure (Q.SectionCoordinates n r j) :=
  (Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod
    ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx)))
def uP (n r j : ℕ) (p : Q.SectionCoordinates n r j) : Matrix (Fin n) (Fin n) Q.x.K := Q.stabiliserQuotientSection n r j p.1 p.2.1 p.2.2.1 p.2.2.2
end QL

def InertOrbitTwoSections : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∀ j : ℕ, r' + 1 < j → j + (r' + 1) ≤ m + 1 →
    ∃ (c : kˣ) (j' : ℤ), ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ (x : Fin (r' + 1) → Q.x.K) (g : Q.x.G (r' + 1)),
      ∫ p, Φ (Q.act (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) (j - 1)))
          (Q.uP (m + 1) (r' + 1) (j - 1) p * Q.nRow (m + 1) (r' + 1) j x * Q.ul (m + 1) g.val)) *
          conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) (j - 1) p)) ∂Q.muJ (m + 1) (r' + 1) (j - 1) =
        ((‖algebraMap k Q.x.K c‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * lam ^ j' *
        ∫ q : Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K), (Q.Dx.ψ (-(∑ i, x i * q.2 i)) : ℂ) *
          Φ (Q.act (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) j))
            (Q.uP (m + 1) (r' + 1) j q.1 * Q.nCol (m + 1) (r' + 1) j q.2 * Q.ul (m + 1) g.val)) *
          conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) j q.1)) ∂(Q.muJ (m + 1) (r' + 1) j).prod (Measure.pi fun _ => Q.Dx.dx)

def InertTwoSectionsOfJointIntegrable : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertOrbitalJointIntegrable (F := F) (k := k) → InertOrbitTwoSections (F := F) (k := k)
def InertStepZeroOfTwoSections : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertOrbitalIntegrable (F := F) (k := k) → InertOrbitalJointIntegrable (F := F) (k := k) → InertOrbitTwoSections (F := F) (k := k) → InertFactoredStepZero (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
