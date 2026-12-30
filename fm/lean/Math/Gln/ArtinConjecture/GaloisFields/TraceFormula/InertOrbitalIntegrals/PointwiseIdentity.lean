import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.ColumnMove
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def PtBSt2 : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∀ j l : ℕ, r' + 1 < j → j < m + 1 →
    j + (r' + 1) = m + 1 + (l + 1) →
    ∃ (c : kˣ) (j' : ℤ), ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ η : (Fin (r' + 1) → Q.x.K) → ℂ, IsLocallyConstant η → HasCompactSupport η →
    ∀ b : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K, IsUnit b.det →
      Q.Iin (m + 1) (r' + 1) (j - 1) (Q.avR (m + 1) (r' + 1) j η Φ) (Q.ul (m + 1) b) =
        ((‖algebraMap k Q.x.K c‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * lam ^ j' * ((‖b.det‖ : ℝ) : ℂ) *
        ∫ cc : Fin (l + 1) → Q.y.K,
          (∫ p : Q.SectionCoordinates (m + 1) (r' + 1) j, Q.avC (m + 1) (r' + 1) j η Φ (Q.act (Q.sX (m + 1) (r' + 1) (Q.eJ (m + 1) (r' + 1) j))
              (Q.nCol (m + 1) (r' + 1) j (Q.zc (r' + 1) (l + 1) cc) * (Q.uP (m + 1) (r' + 1) j p * Q.ul (m + 1) b))) *
            conj (Q.inertSuperdiagonalCharacter (Q.uP (m + 1) (r' + 1) j p)) ∂Q.muJ (m + 1) (r' + 1) j) *
          conj (Q.Dy.ψ (cc ⟨l, by omega⟩) : ℂ) ∂Measure.pi fun _ => Q.Dy.dx

def InertPointwiseIdentityAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertOrbitalIntegrable (F := F) (k := k) → InertOrbitalJointIntegrable (F := F) (k := k) → PtBSt2 (F := F) (k := k)
def InertStepPosOfPointwiseIdentity : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  PtBSt2 (F := F) (k := k) → InertOrbitalIntegrable (F := F) (k := k) → InertOrbitalJointIntegrable (F := F) (k := k) → InertFactoredStepPos (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
