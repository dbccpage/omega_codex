import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.PointwiseIdentity
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

namespace QL
variable {G : Glob F k} (Q : QL G)
def lastColumnUnipotent₂ (r l : ℕ) (c : Fin l → Q.y.K) : Matrix (Fin r) (Fin r) Q.x.K := of fun i k =>
  if i = k then 1 else if h : i.val < l ∧ k.val = l then Q.δv * Q.e.f (c ⟨i.val, h.1⟩) else 0
def LowerTranslatedPoint (n r j L : ℕ) (y : Fin L → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K :=
  Q.act (Q.sX n r (Q.eJ n r j)) (Q.nRow n r j (-(Q.δv • Q.zc r L y)))
def OrbitalIntegralAtTranslatedPoint (n r j L : ℕ) (y : Fin L → Q.y.K) (Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (M : Matrix (Fin n) (Fin n) Q.x.K) : ℂ :=
  ∫ p : Q.SectionCoordinates n r (j - 1), Ψ (Q.act (Q.LowerTranslatedPoint n r j L y) (Q.uP n r (j - 1) p * M)) * conj (Q.inertSuperdiagonalCharacter (Q.uP n r (j - 1) p))
    ∂Q.muJ n r (j - 1)
end QL

def StabYSt : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QL G) (j l : ℕ), r' + 1 < j → j < m + 1 →
  j + (r' + 1) = m + 1 + (l + 1) → ∀ (y cc : Fin (l + 1) → Q.y.K) (Ψ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ)
  (M : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K),
    Q.OrbitalIntegralAtTranslatedPoint (m + 1) (r' + 1) j (l + 1) y Ψ (Q.ul (m + 1) (Q.lastColumnUnipotent₂ (r' + 1) (l + 1) cc) * M) =
      (Q.Dy.ψ (∑ i, y i * cc i) : ℂ) * Q.OrbitalIntegralAtTranslatedPoint (m + 1) (r' + 1) j (l + 1) y Ψ M

def RegYSt : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QL G) (ω : Q.x.Kˣ →* ℂˣ)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → ∀ j l : ℕ, r' + 1 < j → j < m + 1 →
  j + (r' + 1) = m + 1 + (l + 1) → ∀ η : (Fin (r' + 1) → Q.x.K) → ℂ, IsLocallyConstant η → HasCompactSupport η →
  ∀ b : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K, IsUnit b.det →
    IsLocallyConstant (fun y => Q.OrbitalIntegralAtTranslatedPoint (m + 1) (r' + 1) j (l + 1) y (Q.avR (m + 1) (r' + 1) j η Φ) (Q.ul (m + 1) b)) ∧
    HasCompactSupport (fun y => Q.OrbitalIntegralAtTranslatedPoint (m + 1) (r' + 1) j (l + 1) y (Q.avR (m + 1) (r' + 1) j η Φ) (Q.ul (m + 1) b))

def OrbitalFibreIntegralIdentity : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∀ j l : ℕ, r' + 1 < j → j < m + 1 →
    j + (r' + 1) = m + 1 + (l + 1) →
    ∃ (c : kˣ) (j' : ℤ), ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ η : (Fin (r' + 1) → Q.x.K) → ℂ, IsLocallyConstant η → HasCompactSupport η →
    ∀ b : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K, IsUnit b.det →
      (∫ y : Fin (l + 1) → Q.y.K, Q.OrbitalIntegralAtTranslatedPoint (m + 1) (r' + 1) j (l + 1) y (Q.avR (m + 1) (r' + 1) j η Φ) (Q.ul (m + 1) b)
          ∂Measure.pi fun _ => Q.Dy.dx) =
        ((‖algebraMap k Q.x.K c‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * lam ^ j' * ((‖b.det‖ : ℝ) : ℂ) *
          Q.Iin (m + 1) (r' + 1) j (Q.avC (m + 1) (r' + 1) j η Φ) (Q.ul (m + 1) b)

def YStab : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], StabYSt (F := F) (k := k)
def YReg : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertOrbitalIntegrable (F := F) (k := k) → InertOrbitalJointIntegrable (F := F) (k := k) → RegYSt (F := F) (k := k)
def OrbitalFibreIdentityOfIntegrable : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertOrbitalIntegrable (F := F) (k := k) → InertOrbitalJointIntegrable (F := F) (k := k) → OrbitalFibreIntegralIdentity (F := F) (k := k)
def InertPointwiseReductionAllFields : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  StabYSt (F := F) (k := k) → RegYSt (F := F) (k := k) → OrbitalFibreIntegralIdentity (F := F) (k := k) → PtBSt2 (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
