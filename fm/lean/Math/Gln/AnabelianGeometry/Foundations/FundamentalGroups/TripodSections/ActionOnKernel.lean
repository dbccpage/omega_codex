import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.UnramifiedLimit

noncomputable section

namespace PadicSections
namespace G
namespace Fin0

open B HR GenusZeroSpecialisation

variable {K : Type} [Field K]

def MovesRootsByPowerOfUnity {l : ℕ} (ze : ℕ → HE.Cl K) (e : TripodPairGroup K l) (c : TM K l) (m : ℕ) : Prop :=
  ∀ (n : ℕ) (y : TM K l), y ^ (l ^ n) = c → e.1.2 y = cM l (GenusZeroFrobeniusCriterion.a3 K) (ze n) ^ m * y

def ActsAsCuspGenerators {l : ℕ} (ze : ℕ → HE.Cl K) {W : Subgroup (HE.GK K)} (s : W →* TripodPairGroup K l) (c : TM K l) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∃ g0 g1 : W, MovesRootsByPowerOfUnity ze (s g0) c m ∧ MovesRootsByPowerOfUnity ze (s g0) (1 - c) 0 ∧ MovesRootsByPowerOfUnity ze (s g1) c 0 ∧
    MovesRootsByPowerOfUnity ze (s g1) (1 - c) m

def AdS {l : ℕ} {W : Subgroup (HE.GK K)} (s : W →* TripodPairGroup K l) : W →* MulAut (Tpi K l).ker :=
  (MulAut.conjNormal (H := (Tpi K l).ker)).comp s

end Fin0

def SectionPureConclusion : Prop :=
  ∀ (l : ℕ), l.Prime → 5 ≤ l → ∀ (K : Type) [Field K] [NumberField K] (ze : ℕ → HE.Cl K),
    GenusZeroSpecialisation.IsCompatiblePrimitiveRootsOfUnity l ze → ∀ W : Subgroup (HE.GK K), IsOpen (W : Set (HE.GK K)) →
  ∀ s : W →* Fin0.TripodPairGroup K l, Continuous s → (∀ g, Fin0.Tpi K l (s g) = g) →
    Fin0.ActsAsCuspGenerators ze s (HR.tM l (GenusZeroFrobeniusCriterion.a3 K)) → B.PureGroupConclusion l (Fin0.Tpi K l).ker W (Fin0.AdS s)

end G
end PadicSections
