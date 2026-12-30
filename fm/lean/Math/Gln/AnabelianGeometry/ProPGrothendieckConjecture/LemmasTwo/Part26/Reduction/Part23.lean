import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part22

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open AbsoluteGrothendieck.L0 (Qb)
def LevelReducesToLevel : Prop := ForallTowerResidueData fun p _ X k _ ρ _ V => ∀ n, ¬ p ∣ n → HoldsOnReduction X ρ V.toSubgroup fun Y _ r _ => HoldsOnReduction X ρ (Lw V.toSubgroup n) fun T _ r' _ => ∀ ψ : Y.F →ₐ[k] T.F,
  (∀ a ∈ fx (Qb p) X.T.af V.toSubgroup, X.v a ≤ 1 → ψ (r a) = r' a) → CurvesPositiveChar.CoveringFullnessCondition ψ n
def OfX2 : Prop := Z.TowerLayersStatement → LayerLevelsStatement → LayersOverTameLayer → CurvesPositiveChar.ReductionBasicStatement → CurvesPositiveChar.HS → CurvesPositiveChar.ReductionDivisorsAndGenus → CurvesPositiveChar.TorsionRank → LevelReducesToLevel
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
