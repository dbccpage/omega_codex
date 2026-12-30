import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.LowerCentralSeries
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.TraceFormula
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.TowerLayers

namespace PadicSections
namespace G
namespace Kal
open B MultiplicityOne₂ FrattiniFrame Matrix

def FoxCoordinatesOnFreeGroup : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] g (x : J g → F) (ab : F → T0 l g), IsPresented l F x ∅ → Continuous ab →
  (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) → ∃ z : ∀ t : Tor l (T0 l g), J g → TwistedContinuousCocycles₂ ab t,
    (∀ t i j, (z t i).1 (x j) = if i = j then 1 else 0) ∧ (∀ t, ∀ w ∈ TwistedContinuousCocycles₂ ab t, ∀ f, w f = ∑ i, w (x i) * (z t i).1 f) ∧
    (∀ i f, Bd ⊥ 1 fun t => (z t i).1 f) ∧ ∀ f ∈ (Subgroup.normalClosure {FreeGroup.lift x (surfaceWord g)}).topologicalClosure,
      ∃ v, Bd ⊥ 1 v ∧ ∀ t i, (z t i).1 f = v t * ct t i
def PolynomialKillsAdditiveMaps : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (φ : MulAut F) (Q : ℕ), Gd l φ Q → ∃ P : Polynomial ℤ, P.Monic ∧
  (∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ‖z‖ ^ 2 = (Q : ℝ)) ∧ ∀ χ : F → Kb l, Continuous χ → (∀ a b, χ (a * b) = χ a + χ b) →
    ∀ f, (P.sum fun k a => (a : Kb l) * χ ((φ ^ k) f)) = 0
def FrameAutomorphismReduction : Prop := PresentationProperty → LowerCentralSeriesProperty → DegreeTwoCoordinates → FrameAutomorphismProperty
def TwistedCocycleSpaceReduction : Prop := FreeGroupAuxiliaryProperty → FoxCoordinatesOnFreeGroup → TwistedCocycleSpaceProperty
def FrobeniusActionClosureReduction : Prop := FilledLayerInTower → FrobeniusActionClosureProperties
def PolynomialKillsAdditiveMapsReduction : Prop := FrameAutomorphismProperty → DegreeTwoCoordinates → PolynomialKillsAdditiveMaps
def FrobeniusActionOnCocyclesReduction : Prop := FrobeniusActionClosureProperties → PolynomialKillsAdditiveMaps → FrobeniusActionOnCocycles
def CocycleModelReduction : Prop := ConditionAtPrimeL → FreeGroupAuxiliaryProperty → CompactLiftGroup → FoxCoordinatesOnFreeGroup → TwistedCocycleSpaceProperty → FrobeniusActionClosureProperties → FrobeniusActionWeights → FrobeniusActionOnCocycles → FrobeniusActionDeterminant → CocycleModelProperty
def FrobeniusActionWeightsReduction : Prop := WeilWeightProperties → TwistedCocycleSpaceProperty → PolynomialKillsAdditiveMaps → CocycleTraceFormula → MatrixTraceNewtonIdentities → FrobeniusActionWeights

end Kal
end G
end PadicSections
