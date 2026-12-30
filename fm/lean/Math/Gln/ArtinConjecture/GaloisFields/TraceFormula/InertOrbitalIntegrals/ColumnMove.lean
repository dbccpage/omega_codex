import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.OrbitIntegrability
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

namespace QL
variable {G : Glob F k} (Q : QL G)
def zc (r l : ℕ) (c : Fin l → Q.y.K) : Fin r → Q.x.K := fun i => if h : i.val < l then Q.e.f (c ⟨i.val, h⟩) else 0
def Iin (n r j : ℕ) (Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (M : Matrix (Fin n) (Fin n) Q.x.K) : ℂ :=
  ∫ p : Q.SectionCoordinates n r j, Ψ (Q.act (Q.sX n r (Q.eJ n r j)) (Q.uP n r j p * M)) * conj (Q.inertSuperdiagonalCharacter (Q.uP n r j p)) ∂Q.muJ n r j
def avR (n r j : ℕ) (η : (Fin r → Q.x.K) → ℂ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) : Matrix (Fin n) (Fin n) Q.x.K → ℂ :=
  fun s => ∫ x, η x * Φ (Q.act s (Q.nRow n r j x)) ∂Measure.pi fun _ => Q.Dx.dx
def avC (n r j : ℕ) (η : (Fin r → Q.x.K) → ℂ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) : Matrix (Fin n) (Fin n) Q.x.K → ℂ :=
  fun s => ∫ z, (∫ x, η x * (Q.Dx.ψ (-(∑ i, x i * z i)) : ℂ) ∂Measure.pi fun _ => Q.Dx.dx) *
    Φ (Q.act s (Q.nCol n r j z)) ∂Measure.pi fun _ => Q.Dx.dx
end QL

def ColumnMovePointwiseStep : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∀ j l : ℕ, r' + 1 < j → j < m + 1 →
    j + (r' + 1) = m + 1 + (l + 1) →
    ∃ (c : kˣ) (j' : ℤ), ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ η : (Fin (r' + 1) → Q.x.K) → ℂ, IsLocallyConstant η → HasCompactSupport η →
    ∀ b : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K, IsUnit b.det →
      Q.Iin (m + 1) (r' + 1) (j - 1) (Q.avR (m + 1) (r' + 1) j η Φ) (Q.ul (m + 1) b) =
        ((‖algebraMap k Q.x.K c‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * lam ^ j' * ((‖b.det‖ : ℝ) : ℂ) *
        ∫ cc : Fin (l + 1) → Q.y.K,
          Q.Iin (m + 1) (r' + 1) j (Q.avC (m + 1) (r' + 1) j η Φ)
            (Q.nCol (m + 1) (r' + 1) j (Q.zc (r' + 1) (l + 1) cc) * Q.ul (m + 1) b) *
          conj (Q.Dy.ψ (cc ⟨l, by omega⟩) : ℂ) ∂Measure.pi fun _ => Q.Dy.dx

def ColumnMovePointwiseStepAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertOrbitalIntegrable (F := F) (k := k) → InertOrbitalJointIntegrable (F := F) (k := k) → ColumnMovePointwiseStep (F := F) (k := k)
def InertStepPosOfPointwise : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  ColumnMovePointwiseStep (F := F) (k := k) → InertOrbitalIntegrable (F := F) (k := k) → InertOrbitalJointIntegrable (F := F) (k := k) → InertFactoredStepPos (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
