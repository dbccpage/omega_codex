import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.PointwiseReduction
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def OrbitIdentityPointwisePos : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∀ j l : ℕ, r' + 1 < j → j < m + 1 →
    j + (r' + 1) = m + 1 + (l + 1) →
    ∃ (c : kˣ) (j' : ℤ), ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ (x : Fin (r' + 1) → Q.x.K) (g : Q.x.G (r' + 1)),
      ∫ q : (Fin (l + 1) → Q.y.K) × Q.SectionCoordinates (m + 1) (r' + 1) (j - 1),
          Φ (Q.act (Q.LowerTranslatedPoint (m + 1) (r' + 1) j (l + 1) q.1)
            (Q.uP (m + 1) (r' + 1) (j - 1) q.2 * Q.nRow (m + 1) (r' + 1) j x * Q.ul (m + 1) g.val)) *
          conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) (j - 1) q.2))
          ∂(Measure.pi fun _ => Q.Dy.dx).prod (Q.muJ (m + 1) (r' + 1) (j - 1)) =
        ((‖algebraMap k Q.x.K c‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * lam ^ j' *
        ∫ q : Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K), (Q.Dx.ψ (-(∑ i, x i * q.2 i)) : ℂ) *
          Φ (Q.act (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) j))
            (Q.uP (m + 1) (r' + 1) j q.1 * Q.nCol (m + 1) (r' + 1) j q.2 * Q.ul (m + 1) g.val)) *
          conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) j q.1)) ∂(Q.muJ (m + 1) (r' + 1) j).prod (Measure.pi fun _ => Q.Dx.dx)

def OrbitUnionJointIntegrable : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QL G) (ω : Q.x.Kˣ →* ℂˣ)
  (Ψ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Ψ → ∀ j l : ℕ, r' + 1 < j → j < m + 1 →
  j + (r' + 1) = m + 1 + (l + 1) → ∀ g : Q.x.G (r' + 1),
    Integrable (fun q : (Fin (l + 1) → Q.y.K) × Q.SectionCoordinates (m + 1) (r' + 1) (j - 1) =>
      Ψ (Q.act (Q.LowerTranslatedPoint (m + 1) (r' + 1) j (l + 1) q.1) (Q.uP (m + 1) (r' + 1) (j - 1) q.2 * Q.ul (m + 1) g.val)) *
        conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) (j - 1) q.2)))
      ((Measure.pi fun _ => Q.Dy.dx).prod (Q.muJ (m + 1) (r' + 1) (j - 1)))

def CoreInt1St : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QL G) (ω : Q.x.Kˣ →* ℂˣ)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → ∀ j l : ℕ, r' + 1 < j → j < m + 1 →
  j + (r' + 1) = m + 1 + (l + 1) → ∀ g : Q.x.G (r' + 1),
    Integrable (fun q : Q.SectionCoordinates (m + 1) (r' + 1) j × (Fin (r' + 1) → Q.x.K) =>
      Φ (Q.act (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) j))
        (Q.uP (m + 1) (r' + 1) j q.1 * Q.nCol (m + 1) (r' + 1) j q.2 * Q.ul (m + 1) g.val)) *
        conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) j q.1)))
      ((Q.muJ (m + 1) (r' + 1) j).prod (Measure.pi fun _ => Q.Dx.dx))

def OrbitIdentityPosOfIntegrable : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  OrbitUnionJointIntegrable (F := F) (k := k) → CoreInt1St (F := F) (k := k) → OrbitIdentityPointwisePos (F := F) (k := k)
def OrbitUnionIntegrableAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], OrbitUnionJointIntegrable (F := F) (k := k)
def YCoreInt1 : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], CoreInt1St (F := F) (k := k)
def OrbitalFibreIdentityOfParts : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  OrbitIdentityPointwisePos (F := F) (k := k) → OrbitUnionJointIntegrable (F := F) (k := k) → CoreInt1St (F := F) (k := k) → OrbitalFibreIntegralIdentity (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
