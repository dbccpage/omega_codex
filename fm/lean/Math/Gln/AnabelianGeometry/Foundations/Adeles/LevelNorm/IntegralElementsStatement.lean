import Gln.AnabelianGeometry.Foundations.Adeles.LevelNorm.NormResidueDefs

namespace PadicSections
namespace G

open Classical

def IntegralIffMemValuationRings : Prop :=
  ∀ (K K' : Type) [Field K] [Field K'] [Algebra K K'] (O : ValuationSubring K) (t : K)
    (S : Finset (ValuationSubring K')), (∀ O', O' ∈ S ↔ O'.comap (algebraMap K K') = O) →
    isUnramifiedDVRSetting O t S →
    ∀ x : K', (∀ O' ∈ S, x ∈ O') ↔
      ∃ p : Polynomial O, p.Monic ∧ p.eval₂ ((algebraMap K K').comp O.subtype) x = 0

def ResiduesAboveSurjective : Prop :=
  ∀ (K K' : Type) [Field K] [Field K'] [Algebra K K'] (O : ValuationSubring K) (t : K)
    (S : Finset (ValuationSubring K')), (∀ O', O' ∈ S ↔ O'.comap (algebraMap K K') = O) →
    isUnramifiedDVRSetting O t S →
    ∀ y : (O' : {O' // O' ∈ S}) → IsLocalRing.ResidueField O'.1,
      ∃ c : K', (∀ O' ∈ S, c ∈ O') ∧ ∀ O' : {O' // O' ∈ S}, residueOrZero₂ O'.1 c = y O'

def ResidueOfNormEqProd : Prop :=
  ∀ (K K' : Type) [Field K] [Field K'] [Algebra K K'] (O : ValuationSubring K) (t : K)
    (S : Finset (ValuationSubring K')) (hS : ∀ O', O' ∈ S ↔ O'.comap (algebraMap K K') = O),
    isUnramifiedDVRSetting O t S →
    ∀ c : K', (∀ O' ∈ S, c ∈ O') →
      Algebra.norm K c ∈ O ∧
      residueOrZero₂ O (Algebra.norm K c) =
        ∏ O' ∈ S.attach, residueNormOver O O'.1 ((hS O'.1).1 O'.2) (residueOrZero₂ O'.1 c)

def IntegralMatrixRepresentation : Prop :=
  ∀ (K K' : Type) [Field K] [Field K'] [Algebra K K'] (O : ValuationSubring K) (t : K)
    (S : Finset (ValuationSubring K')) (hS : ∀ O', O' ∈ S ↔ O'.comap (algebraMap K K') = O),
    isUnramifiedDVRSetting O t S →
    ∃ (n : ℕ) (M : K' →ₐ[K] Matrix (Fin n) (Fin n) K),
      (∀ x : K', (M x).det = Algebra.norm K x) ∧
      (∀ c : K', (∀ O' ∈ S, c ∈ O') → ∀ i j, M c i j ∈ O) ∧
      ∀ c : K', (∀ O' ∈ S, c ∈ O') →
        (Matrix.of fun i j => residueOrZero₂ O (M c i j)).rank =
          ∑ O' ∈ S.attach.filter (fun O' => residueOrZero₂ O'.1 c ≠ 0),
            residueDegreeOver O O'.1 ((hS O'.1).1 O'.2)

def DetOfIdempotentModPower : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] (n N : ℕ) (t : R), t ∈ IsLocalRing.maximalIdeal R →
    ∀ E Y : Matrix (Fin n) (Fin n) R, E * E - E = t ^ N • Y →
      ∃ z : R, (Matrix.scalar (Fin n) t + (1 - t) • E).det =
        t ^ (n - (E.map (IsLocalRing.residue R)).rank) + t ^ N * z

end G
end PadicSections
