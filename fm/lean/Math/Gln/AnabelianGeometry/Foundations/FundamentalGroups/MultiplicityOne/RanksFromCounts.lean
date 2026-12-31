import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.DescentStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.SelfMapMatrix
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.TraceFormulaWeight
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.GroupStatements
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusPlaces.HermiteFrobeniusStatement

noncomputable section
open Pointwise
namespace PadicSections
namespace G
open B MultiplicityOne₂ FrattiniFrame

def RankOfPointCounts : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (Q : ℕ) (S : Bool → Set (HPlace C.k C.L))
    (ph : ∀ b, twT C.k C.L C.A l (S b) ≃+* twT C.k C.L C.A l (S b)) (H : ∀ b, Subgroup (towerGaloisGroup₂ C.k C.L C.A l (S b))),
    (∀ b, twHypS (S b) ∧ twFrob Q (ph b) ∧ IsOpen (H b : Set (towerGaloisGroup₂ C.k C.L C.A l (S b))) ∧ ptStab (H b) (ph b)) →
    (∀ s : ℕ, 1 ≤ s → {V | V ∈ towerLayerFixedPlaces (H true) (ph true ^ s) ∧ ¬ ptOverS (H true) V}.ncard =
      {V | V ∈ towerLayerFixedPlaces (H false) (ph false ^ s) ∧ ¬ ptOverS (H false) V}.ncard) →
    fixedLayerDegreeZeroTorsion C (S true) (H true) = fixedLayerDegreeZeroTorsion C (S false) (H false)

def EqualRanksOfParts : Prop := TowerBasicProperties → AuxiliaryStatementTwentyOne → LayerPointCount → RankOfPointCounts → AuxiliaryStatementTwenty

def NumberFieldAtOfParts : Prop := HermiteFrobeniusOpenSubgroup → DeepMatchedSubgroups → WitnessBasicProperties → TowerGroupProLFinitelyGenerated → Nf0SL2.Iso → ∀ n, 1 ≤ n → MultiplicityOneAt n → MultiplicityOneNumberFieldAt n

end G
end PadicSections
