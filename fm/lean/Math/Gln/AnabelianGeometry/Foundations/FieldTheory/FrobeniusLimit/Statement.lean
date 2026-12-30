import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PuncturedLine.KummerFamily

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {K : Type} [Field K]

def S3PowM (p l : ℕ) {n : ℕ} (bU : PointsAtPlaces p K n) (z : Fin n → Option (HE.Cl K)) (N : ℕ)
    (Si : Set (ValuationSubring K)) : Prop :=
  ∃ b0 : ℕ, ∀ b : ℕ, b0 ≤ b → ∃ m : ℕ, ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet Si, ∀ d : ℕ, HE.DegIs p u d →
    d ∣ orderOf (p : ZMod (l ^ b)) → ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n,
      u.valuation (((GenusZeroPrimeToP.xOf (bU u) x : HR.kF (K := K) p) : HE.Cl K) ^ N -
        GenusZeroPrimeToP.xOf z x ^ (p ^ m * N)) < 1

def PowersReduceToPoints (p l : ℕ) {n : ℕ} (bU : PointsAtPlaces p K n) (z : Fin n → Option (HE.Cl K))
    (Si : Set (ValuationSubring K)) : Prop :=
  ∃ b0 : ℕ, ∀ b : ℕ, b0 ≤ b → ∃ m : ℕ, ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet Si, ∀ d : ℕ, HE.DegIs p u d →
    d ∣ orderOf (p : ZMod (l ^ b)) → ∀ i, GenusZeroPrimeToP.RedEq p u ((z i).map fun w => w ^ (p ^ m)) (bU u i)

def IsNormalizedUnitTuple (S : Set (ValuationSubring K)) {n : ℕ} (z : Fin n → Option (HE.Cl K))
    (Si : Set (ValuationSubring K)) : Prop :=
  HR.PtNorm z ∧ (∀ (g : HE.GK K) i, Option.map (⇑g) (z i) = z i) ∧ Si.Finite ∧ S ⊆ Si ∧
    ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet Si, ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, u.valuation (GenusZeroPrimeToP.xOf z x) = 1

def ExistsTupleMatchingPowers : Prop :=
  NoE fun p l K _ S n bU kl => IsEquivariantPoints p S bU → IsKummerFamily p l S bU kl → KummerApproximationProperty p l S bU kl →
    (∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, ∀ c g, GenusZeroPrimeToP.FixesConstants₂ p g → kl x c g = 1) ∨
    ∃ (z : Fin n → Option (HE.Cl K)) (Si : Set (ValuationSubring K)) (N : ℕ),
      IsNormalizedUnitTuple S z Si ∧ 1 ≤ N ∧ S3PowM p l bU z N Si

def PointsMatchOfPowers : Prop :=
  NoE fun p l K _ S n bU _ => IsEquivariantPoints p S bU → ∀ (z : Fin n → Option (HE.Cl K))
    (Si : Set (ValuationSubring K)) (N : ℕ), IsNormalizedUnitTuple S z Si → 1 ≤ N → S3PowM p l bU z N Si →
    ∃ Si' : Set (ValuationSubring K), IsNormalizedUnitTuple S z Si' ∧ PowersReduceToPoints p l bU z Si'

def FrobeniusLimitKummerForm : Prop :=
  NoE fun p l K _ S n bU kl => IsEquivariantPoints p S bU → IsKummerFamily p l S bU kl → KummerApproximationProperty p l S bU kl →
    ∀ (z : Fin n → Option (HE.Cl K)) (Si : Set (ValuationSubring K)), IsNormalizedUnitTuple S z Si →
    PowersReduceToPoints p l bU z Si → GeometricKummerDichotomy p l S bU kl

theorem s3_of_leaves (hP : ExistsTupleMatchingPowers) (hM : PointsMatchOfPowers) (hD : FrobeniusLimitKummerForm) : S3 := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hK hC S hS bU kl hB hk hV
  rcases hP p l n hp hl hpl hn ka K hK hC S hS bU kl hB hk hV with hc | ⟨z, Si, N, hT, hN, hPM⟩
  · exact Or.inl hc
  · obtain ⟨Si', hT', hPt⟩ := hM p l n hp hl hpl hn ka K hK hC S hS bU kl hB z Si N hT hN hPM
    exact hD p l n hp hl hpl hn ka K hK hC S hS bU kl hB hk hV z Si' hT' hPt

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
