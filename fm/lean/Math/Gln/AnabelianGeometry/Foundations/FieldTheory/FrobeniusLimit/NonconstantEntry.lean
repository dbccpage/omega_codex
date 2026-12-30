import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusLimit.Statement

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {K : Type} [Field K]

def IsNonconstantUnitTuple (p : ℕ) (S : Set (ValuationSubring K)) {n : ℕ} (z : Fin n → Option (HE.Cl K))
    (Si : Set (ValuationSubring K)) : Prop :=
  IsNormalizedUnitTuple S z Si ∧ ∃ i c, z i = some c ∧ c ∉ HE.kSet (K := K) p

def S3PowS : Prop :=
  NoE fun p l K _ S n bU kl => IsEquivariantPoints p S bU → IsKummerFamily p l S bU kl → KummerApproximationProperty p l S bU kl →
    (∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, ∀ c g, GenusZeroPrimeToP.FixesConstants₂ p g → kl x c g = 1) ∨
    ∃ (z : Fin n → Option (HE.Cl K)) (Si : Set (ValuationSubring K)) (N : ℕ),
      IsNonconstantUnitTuple p S z Si ∧ 1 ≤ N ∧ S3PowM p l bU z N Si

def S3MatchS : Prop :=
  NoE fun p l K _ S n bU _ => IsEquivariantPoints p S bU → ∀ (z : Fin n → Option (HE.Cl K))
    (Si : Set (ValuationSubring K)) (N : ℕ), IsNonconstantUnitTuple p S z Si → 1 ≤ N → S3PowM p l bU z N Si →
    ∃ Si' : Set (ValuationSubring K), IsNonconstantUnitTuple p S z Si' ∧ PowersReduceToPoints p l bU z Si'

def S3DirS : Prop :=
  NoE fun p l K _ S n bU kl => IsEquivariantPoints p S bU → IsKummerFamily p l S bU kl → KummerApproximationProperty p l S bU kl →
    ∀ (z : Fin n → Option (HE.Cl K)) (Si : Set (ValuationSubring K)), IsNonconstantUnitTuple p S z Si →
    PowersReduceToPoints p l bU z Si → GeometricKummerDichotomy p l S bU kl

theorem s3_of_cut (hP : S3PowS) (hM : S3MatchS) (hD : S3DirS) : S3 := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hK hC S hS bU kl hB hk hV
  rcases hP p l n hp hl hpl hn ka K hK hC S hS bU kl hB hk hV with hc | ⟨z, Si, N, hT, hN, hPM⟩
  · exact Or.inl hc
  · obtain ⟨Si', hT', hPt⟩ := hM p l n hp hl hpl hn ka K hK hC S hS bU kl hB z Si N hT hN hPM
    exact hD p l n hp hl hpl hn ka K hK hC S hS bU kl hB hk hV z Si' hT' hPt

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
