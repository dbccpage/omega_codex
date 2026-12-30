import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part24

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open AbsoluteGrothendieck.L0 (Qb)
def MB' : Prop := ForallTowerWithNormalLayer fun p _ X z U => ∀ (ζ : ℕ → Qb p) K N₁ Λ₀ (S : Finset X.T.KK) j, ResidueConstantsCondition X K → (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → z = ζ 1 → IsLogarithmicClassLattice X z K N₁ U.toSubgroup Λ₀ → (∀ h ∈ S, IsSectionOfDegree X U.toSubgroup (p ^ j) h) →
  ∃ (V : OpenNormalSubgroup X.P) (i : V.toSubgroup ≤ U.toSubgroup) (Λ : _), ¬ p ∣ V.toSubgroup.index ∧ (∀ n, derivedSeries X.P n ≤ U.toSubgroup → derivedSeries X.P (n + 5) ≤ V.toSubgroup) ∧ IsLogarithmicClassLattice X z K N₁ V.toSubgroup Λ ∧ (∀ E ∈ Λ₀, E ∘ Subgroup.inclusion i ∈ Λ) ∧ ∀ N ≤ V.toSubgroup, QuotientIsFreeProP p (N.subgroupOf V.toSubgroup) →
    IsClassesKilling (N.subgroupOf V.toSubgroup) Λ → SetSubgroupPairCondition (X.TowerInertiaSet X.v) N V.toSubgroup → ∀ᶠ B in atTop, ∀ᶠ a in atTop, ∃ κ : Qb p, ‖κ‖ = ‖ζ a - 1‖ ^ B ∧ ∀ h ∈ S, ScaledRootLeadingTerm X ζ V.toSubgroup N κ j h
def R3 : Prop := ForallTowerResidueData fun p _ X _ _ ρ ζ V => ∀ Λ : Submodule ℤ_[p] (V.toSubgroup → ℤ_[p]), Λ ≤ HomClassModule p → FormsEmbedSpecialFibre X ρ ζ V.toSubgroup Λ → 3 ≤ Module.finrank ℤ_[p] Λ
def OfY2 : Prop := Z.TowerLayersStatement → LayersOverTameLayer → LayerLevelsStatement → CurvesPositiveChar.ReductionBasicStatement → CurvesPositiveChar.ReductionExists → CurvesPositiveChar.HS → CurvesPositiveChar.RiemannRochWithForms → CurvesPositiveChar.ReductionPointsAndForms → CurvesPositiveChar.ReductionDivisorsAndGenus → CurvesPositiveChar.DeckGroupsReduce → (ClassesAndPairing → CurvesPositiveChar.RatiosAndCoordinates → R3) ∧ (CurvesPositiveChar.LevelCoveringReduces → CurvesPositiveChar.LevelCoveringStatement → CurvesPositiveChar.FX → CurvesPositiveChar.FixedSectionPowerIsForm → RestrictionOfForms → NextLayerLatticeEmbeds → NormsInFreeQuotient → MM → FrameAuxiliaryStatement → SectionAuxiliaryStatement → MB')
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
