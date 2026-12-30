import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusLimit.NonconstantEntry

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {K : Type} [Field K]

def AgreesWithFrobeniusPower (p l : ℕ) {n : ℕ} (bU : PointsAtPlaces p K n) (z : Fin n → Option (HE.Cl K))
    (Si : Set (ValuationSubring K)) (Fb : HR.kF (K := K) p ≃+* HR.kF (K := K) p) : Prop :=
  ∀ b1 : ℕ, ∃ b : ℕ, b1 ≤ b ∧ ∃ m : ℕ,
    (∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet Si, ∀ d : ℕ, HE.DegIs p u d → d ∣ orderOf (p : ZMod (l ^ b)) →
      ∀ i, GenusZeroPrimeToP.RedEq p u ((z i).map fun w => w ^ (p ^ m)) (bU u i)) ∧
    ∀ y : HR.kF (K := K) p, y ^ (p ^ orderOf (p : ZMod (l ^ b1))) = y → Fb y = y ^ (p ^ m)

def ExistsFrobeniusPowerLimit : Prop :=
  NoE fun p l K _ S n bU _ => IsEquivariantPoints p S bU → ∀ (z : Fin n → Option (HE.Cl K))
    (Si : Set (ValuationSubring K)), IsNonconstantUnitTuple p S z Si → PowersReduceToPoints p l bU z Si →
    ∃ Fb : HR.kF (K := K) p ≃+* HR.kF (K := K) p, AgreesWithFrobeniusPower p l bU z Si Fb

def KummerFormGeometric : Prop :=
  NoE fun p l K _ S n bU kl => IsEquivariantPoints p S bU → IsKummerFamily p l S bU kl → KummerApproximationProperty p l S bU kl →
    ∀ (z : Fin n → Option (HE.Cl K)) (Si : Set (ValuationSubring K)), IsNonconstantUnitTuple p S z Si →
    ∀ Fb : HR.kF (K := K) p ≃+* HR.kF (K := K) p, AgreesWithFrobeniusPower p l bU z Si Fb →
    ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, ∀ c : ℕ, ∀ g : HE.GK K, GenusZeroPrimeToP.FixesConstants₂ p g → ∀ w : HE.Cl K, w ^ (l ^ c) = GenusZeroPrimeToP.xOf z x →
      ∃ ζ : HR.kF (K := K) p, ((ζ : HR.kF (K := K) p) : HE.Cl K) = g w / w ∧
        kl x c g = ((Fb ζ : HR.kF (K := K) p) : HE.Cl K)

def ExistsReductionPlace : Prop :=
  NoE fun p l K _ S n bU _ => IsEquivariantPoints p S bU → ∀ (z : Fin n → Option (HE.Cl K))
    (Si : Set (ValuationSubring K)), IsNonconstantUnitTuple p S z Si →
    ∀ Fb : HR.kF (K := K) p ≃+* HR.kF (K := K) p, AgreesWithFrobeniusPower p l bU z Si Fb →
    ∃ u1 ∈ GenusZeroPrimeToP.closurePlacesOffSet S, (∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, u1.valuation (GenusZeroPrimeToP.xOf z x) = 1) ∧
      ∀ i, GenusZeroPrimeToP.RedEq p u1 (z i) ((bU u1 i).map Fb.symm)

theorem s3DirS_of_cut (hF : ExistsFrobeniusPowerLimit) (hK : KummerFormGeometric) (hP : ExistsReductionPlace) : S3DirS := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hKf hC S hS bU kl hB hk hV z Si hT hPt
  obtain ⟨Fb, hFb⟩ := hF p l n hp hl hpl hn ka K hKf hC S hS bU kl hB z Si hT hPt
  obtain ⟨u1, hu1, hun, hred⟩ := hP p l n hp hl hpl hn ka K hKf hC S hS bU kl hB z Si hT Fb hFb
  refine Or.inr ⟨z, hT.1.1, hT.1.2.1, u1, hu1, hun, Fb, hred, ?_⟩
  exact hK p l n hp hl hpl hn ka K hKf hC S hS bU kl hB hk hV z Si hT Fb hFb

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
