import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.UnramifiedSection
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.TowerLayers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.LowerCentralSeries
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.Eigenspaces
import Gln.AnabelianGeometry.Foundations.Statements.Sections.PointedIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Witnesses
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement
import Gln.AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.InvariantQuotients
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.TowerIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.NoCuspsDescent

noncomputable section

namespace PadicSections.G.Kal

open B HR MultiplicityOne₂ FrattiniFrame Matrix

variable {K E : Type} [Field K] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ}
def PureWeightLatticeProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (G ι : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Fintype ι]
    [DecidableEq ι] (ρ : G →* Matrix ι ι ℤ_[l]) (z : G → ι → ℤ_[l]), Continuous ρ → Continuous z →
  (∀ g h, z (g * h) = z g + ρ g *ᵥ z h) → Dense {g | ∃ a, z g = ρ g *ᵥ a - a} →
  (∃ (g : G) (p : ℕ) (w : ℤ), 2 ≤ p ∧ w ≠ 0 ∧ RootsHaveWeilWeight ((ρ g).map (algebraMap ℤ_[l] (Kb l))).charpoly p w) → ∃ a, ∀ g, z g = ρ g *ᵥ a - a
def FrattiniTermTwoPureSteps : Prop := ∀ (l : ℕ) [Fact l.Prime] (n : ℕ) (G : Type) [Group G] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* G) (c : Fin n → π.ker), GenusZeroNumberField.Keeps π c → (∃ g, HasWt l π c False g) → ∀ j,
  ∃ N : Fin 3 → Subgroup π.ker, N 0 = frattiniSeries₂ π.ker l j ∧ N 2 ≤ frattiniSeries₂ π.ker l (j + 1) ∧ ∀ i : Fin 2, ∃ (d : ℕ) (a : π.ker → Fin d → ℤ_[l])
    (ρ : E →* Matrix (Fin d) (Fin d) ℤ_[l]), ContinuousOn a (N i.castSucc) ∧ Continuous ρ ∧ Set.SurjOn a (N i.castSucc) Set.univ ∧
    (∀ x ∈ N i.castSucc, (∀ y ∈ N i.castSucc, a (x * y) = a x + a y) ∧ (a x = 0 ↔ x ∈ N i.succ) ∧
      ∀ e, MulAut.conjNormal e x ∈ N i.castSucc ∧ a (MulAut.conjNormal e x) = ρ e *ᵥ a x) ∧ N i.succ ≤ N i.castSucc ∧
    ∀ (C : Cv l) S lab p al ph e, FrobeniusMarkingWitness π c C S lab p al ph e → RootsHaveWeilWeight ((ρ e).map (algebraMap ℤ_[l] (Kb l))).charpoly p (i.1 + 1)
def UniformCurveMarkingReduction : Prop := CurveSolutionUniqueness.InnerFormTowerIsomorphism → FrattiniRigidityAnyCusps → AuxiliaryStatementTwentyFive
def FrobeniusContactClassReduction : Prop := DegreeOnePlacesDensity → WeilWeightProperties → PureWeightLatticeProperty → FrattiniTermTwoPureSteps → FrobeniusContactGivesOneClass
def FrobeniusStablePlacesReduction : Prop := TowerIsoOfFixedPlaces → FrattiniRigidityAnyCusps → TowerMapFrobeniusLimitFactorization → FrobeniusStablePlacesOverOnePoint
def DeepFrobeniusCentralizerReduction : Prop := CurveSolutionUniqueness.InnerFormTowerIsomorphism → FrattiniRigidityAnyCusps → TowerMapFrobeniusLimitFactorization → DeepFrobeniusCentralizerIsPowerLimit
def PureWeightLatticeReduction : Prop := OtherWeightCocyclePrincipal → WeilWeightProperties → PureWeightLatticeProperty
def FrattiniTermPureStepsReduction : Prop := FrameAutomorphismProperty → DegreeTwoCoordinates → FrobeniusActionClosureProperties → FrattiniTermTwoPureSteps

end PadicSections.G.Kal
