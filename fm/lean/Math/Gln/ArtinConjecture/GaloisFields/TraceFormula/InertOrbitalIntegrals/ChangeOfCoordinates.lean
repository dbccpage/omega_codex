import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.OrbitIdentity
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def OrbitSectionsMeasurePreserving : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QL G) (j l : ℕ), r' + 1 < j →
  j < m + 1 → j + (r' + 1) = m + 1 + (l + 1) → ∀ x : Fin (r' + 1) → Q.x.K,
  ∃ Θ : (Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K)) ≃ᵐ ((Fin (l + 1) → Q.y.K) × Q.SectionCoordinates (m + 1) (r' + 1) (j - 1)),
    MeasurePreserving Θ ((Q.muJ (m + 1) (r' + 1) j).prod (Measure.pi fun _ => Q.Dx.dx))
      ((Measure.pi fun _ => Q.Dy.dx).prod (Q.muJ (m + 1) (r' + 1) (j - 1))) ∧
    ∀ q, Q.act (Q.LowerTranslatedPoint (m + 1) (r' + 1) j (l + 1) (Θ q).1)
        (Q.uP (m + 1) (r' + 1) (j - 1) (Θ q).2 * Q.nRow (m + 1) (r' + 1) j x) =
        Q.act (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) j))
          (Q.uP (m + 1) (r' + 1) j q.1 * Q.nCol (m + 1) (r' + 1) j q.2) ∧
      conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) (j - 1) (Θ q).2)) =
        (Q.Dx.ψ (-(∑ i, x i * q.2 i)) : ℂ) * conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) j q.1))

def OrbitSectionsMatchingAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], OrbitSectionsMeasurePreserving (F := F) (k := k)
def OrbitIdentityPosOfMatching : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  OrbitSectionsMeasurePreserving (F := F) (k := k) → OrbitIdentityPointwisePos (F := F) (k := k)
def LeftColSt : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QL G) (j l : ℕ), r' + 1 < j →
  j < m + 1 → j + (r' + 1) = m + 1 + (l + 1) → ∀ (y cc : Fin (l + 1) → Q.y.K)
  (Ψ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K),
    ∫ p : Q.SectionCoordinates (m + 1) (r' + 1) (j - 1), Ψ (Q.act (Q.LowerTranslatedPoint (m + 1) (r' + 1) j (l + 1) y)
        (Q.nCol (m + 1) (r' + 1) j (Q.zc (r' + 1) (l + 1) cc) * (Q.uP (m + 1) (r' + 1) (j - 1) p * M))) *
      conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) (j - 1) p)) ∂Q.muJ (m + 1) (r' + 1) (j - 1) =
    Q.OrbitalIntegralAtTranslatedPoint (m + 1) (r' + 1) j (l + 1) y Ψ M

def YLeftCol : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], LeftColSt (F := F) (k := k)
def YStab2 : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  LeftColSt (F := F) (k := k) → StabYSt (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
