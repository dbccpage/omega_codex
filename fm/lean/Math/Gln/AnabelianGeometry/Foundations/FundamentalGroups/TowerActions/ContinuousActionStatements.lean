import Gln.AnabelianGeometry.Foundations.Statements.OrbifoldLevels.DivisibleElements
import Gln.AnabelianGeometry.Foundations.Statements.OrbifoldLevels.InductiveStep
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerActions.ArbitraryRamificationStatements

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

noncomputable section

def Sa {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) (s : HE.GK K →* RingAut (MarkedLineTower l a)) : Prop :=
  (∀ y : MarkedLineTower l a, IsOpen {g : HE.GK K | s g y = y}) ∧ ∀ (g : HE.GK K) (x : HE.Cl K), s g (cM l a x) = cM l a (g x)
def TowerCurveFixesPlace : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → IsNonisotrivial p a → ∀ (s : HE.GK K →* RingAut (MarkedLineTower l a)) (S : Set (ValuationSubring K)) (H : Subgroup (MarkedLineGaloisGroup l a)), Sa l a s → S.Finite → IsOpen (H : Set (MarkedLineGaloisGroup l a)) →
  (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∀ g : HE.GK K, HE.InertAt g u → ∀ σ ∈ H, ∀ y : MarkedLineTower l a, s g (σ y) = σ (s g y)) →
  ∃! P : TowerPlaceOfMarkedLine l a, ∀ (g : HE.GK K) (y : MarkedLineTower l a), s g y ∈ P.1 ↔ y ∈ P.1
def TowerCurveFixesPlaceAnyRamification : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → IsNonisotrivial p a → ∀ s : HE.GK K →* RingAut (MarkedLineTower l a), Sa l a s → ∃! P : TowerPlaceOfMarkedLine l a, ∀ (g : HE.GK K) (y : MarkedLineTower l a), s g y ∈ P.1 ↔ y ∈ P.1
def NonisotrivialContinuousTowerAction : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (n : ℕ) (a : Fin n → Option (HE.Cl K)), 3 ≤ n → PtNorm a → IsNonisotrivial p a → ∀ (Γ : Subgroup (HE.GK K)) (s : Γ →* RingAut (MarkedLineTower l a)), ScH l a Γ s → ∃ P : TowerPlaceOfMarkedLine l a, ∀ g : Γ, OMv l a (⇑(s g)) P P
def TowerCurvePlaceReduction : Prop := TowerGroupProperties → OBo → OUl → TowerCurveFixesPlace
def ContinuousTowerActionReduction : Prop := SectionLawAnyRamification → NonisotrivialContinuousTowerAction
def TowerCurvePlaceAnyRamifReduction : Prop := NonisotrivialContinuousTowerAction → OUl → TowerCurveFixesPlaceAnyRamification

end

end PuncturedLineSections
end G
end PadicSections
