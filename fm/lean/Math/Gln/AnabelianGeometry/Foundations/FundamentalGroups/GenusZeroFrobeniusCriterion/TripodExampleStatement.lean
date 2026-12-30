import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.CorollaryStatements

noncomputable section

namespace PadicSections
namespace G

open B HR GenusZeroSpecialisation

def GenusZeroFrobeniusCriterion.a3 (K : Type) [Field K] : Fin 3 → Option (HE.Cl K) := ![some 0, some 1, none]

def Nf0NonEmpty : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (K : Type) [Field K] [NumberField K],
    CompactSpace (TowerAutPairGroup l (GenusZeroFrobeniusCriterion.a3 K)) ∧ T2Space (TowerAutPairGroup l (GenusZeroFrobeniusCriterion.a3 K)) ∧
    TotallyDisconnectedSpace (TowerAutPairGroup l (GenusZeroFrobeniusCriterion.a3 K)) ∧
    ∃ (c : Fin 3 → (towerPairProj l (GenusZeroFrobeniusCriterion.a3 K)).ker) (S : Set (ValuationSubring K)),
      GenusZeroNumberField.Hyp l (towerPairProj l (GenusZeroFrobeniusCriterion.a3 K)) (towerPairProj l (GenusZeroFrobeniusCriterion.a3 K)) c c S

end G
end PadicSections
