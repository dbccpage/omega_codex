import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerApproximation.HilbertNinety

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {K : Type} [Field K]

def orderModPrimePow (p l b : ℕ) : ℕ := orderOf (p : ZMod (l ^ b))

def valPowOrderSubOne (p l b : ℕ) : ℕ := padicValNat l (p ^ orderModPrimePow p l b - 1)

def S2P (p l : ℕ) (S : Set (ValuationSubring K)) {n : ℕ} (bU : PointsAtPlaces p K n) : Prop :=
  ∃ G : ℕ, 1 ≤ G ∧ ∃ (Si : Set (ValuationSubring K)) (t : ℕ) (h : Fin t → K),
    S2Base S Si h ∧ ∃ b0 : ℕ, ∀ b : ℕ, b0 ≤ b → ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n,
    ∃ (ga : (HR.kF (K := K) p)ˣ) (e : Fin t → ℤ), ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet Si, ∀ d : ℕ, HE.DegIs p u d →
      d ∣ orderModPrimePow p l b →
      u.valuation (((GenusZeroPrimeToP.xOf (bU u) x : HR.kF (K := K) p) : HE.Cl K) ^ (G * l ^ valPowOrderSubOne p l b) -
        ((ga : HR.kF (K := K) p) : HE.Cl K) * ∏ i, algebraMap K (HE.Cl K) (h i) ^ e i) < 1

def PrimeToEllPartStatement (RP : RepresentationClauseType) : Prop :=
  NoE fun p l K _ S n bU kl => IsEquivariantPoints p S bU → IsKummerFamily p l S bU kl → RP p l K S n bU → S2P p l S bU

def ApproximationOfPrimeToEllAndKummer : Prop :=
  NoE fun p l _ _ S _ bU kl => IsEquivariantPoints p S bU → IsKummerFamily p l S bU kl → S2P p l S bU → S2K p l S kl →
    S2A p l S bU

theorem approximationClauseHolds_of_primeToPart (RP : RepresentationClauseType) (hP : PrimeToEllPartStatement RP) (h8 : ApproximationOfPrimeToEllAndKummer) : ApproximationClauseStatement RP := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hK hC S hS bU kl hB hk hR
  exact h8 p l n hp hl hpl hn ka K hK hC S hS bU kl hB hk
    (hP p l n hp hl hpl hn ka K hK hC S hS bU kl hB hk hR)
    (kummerClauseHolds RP p l n hp hl hpl hn ka K hK hC S hS bU kl hB hk hR)

theorem s2_of_P (RP : RepresentationClauseType) (hP : PrimeToEllPartStatement RP) (h8 : ApproximationOfPrimeToEllAndKummer) : S2 RP :=
  twoAdicTowerPoints_of_approximation_of_kummer RP (approximationClauseHolds_of_primeToPart RP hP h8) (kummerClauseHolds RP)

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
