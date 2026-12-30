import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SenWeights.HomomorphismWeight
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.SenWeights.Uniqueness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.SenWeights.WeightExistence

namespace AbsoluteGrothendieck.DeterminantFactorization.SenWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem homWeightExistsUnique_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : HomWeightExistsUniqueAtEveryPrime p := by
  intro hp H la hH hc hadd
  obtain ⟨w, hw⟩ := exists_senWeight_of_continuous_additive_atEveryPrime hp H la hH hc hadd
  refine ⟨⟨w, hw, fun w' hw' => hasSenWeight_unique_atEveryPrime hp _ _ _ hw' hw⟩, fun w' hw' σ hσ =>
    hasSenWeight_unique_atEveryPrime hp _ _ _ (hasSenWeight_smul_of_mem H hH la hadd w' hw' σ hσ) hw',
    fun h0 σ hσ => additive_eq_zero_of_senWeight_zero H la hH hc hadd h0 σ hσ⟩

end

end AbsoluteGrothendieck.DeterminantFactorization.SenWeights
