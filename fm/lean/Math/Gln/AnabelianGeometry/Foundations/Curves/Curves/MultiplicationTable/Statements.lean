import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.MultiplicationTable

noncomputable section

universe u

namespace PadicSections
namespace V

open B

def TableStructureIdentities {R : Type*} [CommRing R] {m : ℕ}
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) : Prop :=
  (∀ i j k, c i j k = c j i k) ∧ (∀ j k, c 0 j k = if j = k then 1 else 0) ∧
    ∀ i j l t, ∑ k, c i j k * c k l t = ∑ k, c j l k * c i k t

def TableDiscriminant {R : Type*} [CommRing R] {m : ℕ}
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) : Polynomial R :=
  Matrix.det (fun i j : Fin (m + 1) => ∑ l, c i j l * ∑ k, c l k k)

structure NormalityCertificate (R : Type*) [CommRing R] (m : ℕ) where
  M : ℕ
  r : ℕ
  de : Polynomial R
  q : Polynomial R
  g : Fin r → ℕ × Fin (m + 1) →₀ R
  h : Fin r → ℕ × Fin (m + 1) →₀ R
  e : Fin r → Fin r → ℕ × Fin (m + 1) →₀ R
  s : Fin r → ℕ × Fin (m + 1) →₀ R
  θ : ℕ × Fin (m + 1) →₀ R
  φ : Polynomial R
  a : Polynomial R
  b : Polynomial R
  t : Fin r → ℕ × Fin (m + 1) →₀ R
  α : Polynomial R
  u : Fin r → ℕ × Fin (m + 1) →₀ R
  β : Fin (m + 1) → Polynomial R
  w : Fin (m + 1) → Fin r → ℕ × Fin (m + 1) →₀ R

def CertificatePolyIdentities {R : Type*} [CommRing R] {m : ℕ}
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (C : NormalityCertificate R m) : Prop :=
  C.de.Monic ∧ C.de ^ C.M = TableDiscriminant c * C.q ∧ C.a * C.φ + C.b * Polynomial.derivative C.φ = 1

def CertificateElementIdentities {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) {m : ℕ} (x : S)
    (om : Fin (m + 1) → S) (C : NormalityCertificate R m) : Prop :=
  (∑ i, MulTableEval ψ x om (C.g i) * MulTableEval ψ x om (C.h i) = C.de.eval₂ ψ x) ∧
  (∀ i j, MulTableEval ψ x om (C.g i) * MulTableEval ψ x om (C.h j) =
    C.de.eval₂ ψ x * MulTableEval ψ x om (C.e i j)) ∧
  (∀ i, MulTableEval ψ x om (C.g i) ^ C.M = C.de.eval₂ ψ x * MulTableEval ψ x om (C.s i)) ∧
  (C.φ.eval₂ ψ (MulTableEval ψ x om C.θ) = ∑ i, MulTableEval ψ x om (C.g i) * MulTableEval ψ x om (C.t i)) ∧
  (x = C.α.eval₂ ψ (MulTableEval ψ x om C.θ) + ∑ i, MulTableEval ψ x om (C.g i) * MulTableEval ψ x om (C.u i)) ∧
  ∀ j, om j = (C.β j).eval₂ ψ (MulTableEval ψ x om C.θ) +
    ∑ i, MulTableEval ψ x om (C.g i) * MulTableEval ψ x om (C.w j i)

structure IntegralClosureTable (L FL : Type u) [Field L] [Field FL] [Algebra L FL] where
  m : ℕ
  x : FL
  om : Fin (m + 1) → FL
  d : Fin (m + 1) → ℕ
  c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial L
  deg : MulTableDegreeCondition m d c
  rel : SatisfiesMulTable (algebraMap L FL) c x om
  indep : LinearIndependent L (fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2)
  gen : IntermediateField.adjoin L (insert x (Set.range om)) = ⊤
  full : ∀ f : FL, IsIntegral (Algebra.adjoin L ({x} : Set FL)) f →
    f ∈ Submodule.span L (Set.range fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2)

def IntegralClosureTableExists : Prop :=
  ∀ (L : Type u) [Field L] [NumberField L] (FL : Type u) [Field FL] [Algebra L FL],
    IsFunField L FL → (∃ V : HPlace L FL, V.deg = 1) → Nonempty (IntegralClosureTable L FL)

def NormalityCertificateExists : Prop :=
  ∀ (L : Type u) [Field L] [NumberField L] (FL : Type u) [Field FL] [Algebra L FL],
    IsFunField L FL → ∀ t : IntegralClosureTable L FL, ∃ C : NormalityCertificate L t.m,
      CertificatePolyIdentities t.c C ∧ CertificateElementIdentities (algebraMap L FL) t.x t.om C

def TableMonomialsSpan : Prop :=
  ∀ (R : Type*) [CommRing R] (m : ℕ) (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R),
    Submodule.span R (Set.range (MulTableMonomial R m c)) = ⊤

def TableMonomialsIndependent : Prop :=
  ∀ (K : Type*) [Field K] (m : ℕ) (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K),
    TableStructureIdentities c → LinearIndependent K (MulTableMonomial K m c)

def TableRingIsDomain : Prop :=
  ∀ (K : Type*) [Field K] (m : ℕ) (d : Fin (m + 1) → ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K), MulTableDegreeCondition m d c →
    LinearIndependent K (MulTableMonomial K m c) → IsDomain (MulTableRing K m c)

def TableRingIntegrallyClosed : Prop :=
  ∀ (K : Type*) [Field K] (m : ℕ) (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K)
    (C : NormalityCertificate K m), CertificatePolyIdentities c C →
    CertificateElementIdentities (algebraMap K (MulTableRing K m c)) (Ideal.Quotient.mk _ (MvPolynomial.X none))
      (fun i => Ideal.Quotient.mk _ (MvPolynomial.X (some i))) C →
    IsDomain (MulTableRing K m c) → LinearIndependent K (MulTableMonomial K m c) →
    IsIntegrallyClosed (MulTableRing K m c)

def StructureIdentitiesOfRelations : Prop :=
  ∀ (K : Type*) [Field K] (F' : Type*) [Field F'] [Algebra K F'] (m : ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K) (x : F') (om : Fin (m + 1) → F'),
    SatisfiesMulTable (algebraMap K F') c x om →
    LinearIndependent K (fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2) → TableStructureIdentities c

def TableFieldIsFractionField : Prop :=
  ∀ (K : Type*) [Field K] (F' : Type*) [Field F'] [Algebra K F'] (m : ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K) (x : F') (om : Fin (m + 1) → F'),
    SatisfiesMulTable (algebraMap K F') c x om → IntermediateField.adjoin K (insert x (Set.range om)) = ⊤ →
    ∀ f : F', ∃ p q : ℕ × Fin (m + 1) →₀ K, q ≠ 0 ∧
      f * MulTableEval (algebraMap K F') x om q = MulTableEval (algebraMap K F') x om p

end V
end PadicSections
