import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part29
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part17

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Z
open AbsoluteGrothendieck.L0 (Qb)
def DecompositionFieldImmediate : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra K F] [IsGalois K F] (W : ValuationSubring F) (y : F), y ≠ 0 → (∀ σ : F ≃ₐ[K] F, (∀ a, σ a ∈ W ↔ a ∈ W) → σ y = y) → ∃ g, W.valuation (y - algebraMap K F g) < W.valuation y
def TowerLayersStatement : Prop := T1.ForallSurfaceTower fun p _ X => ∀ (O : OpenSubgroup X.P) L, L = fx (Qb p) X.T.af O → Cv L ∅ ∧ SubfieldAbsoluteValueCondition p L X.v ∧ IsFunctionFieldOfGenus (Qb p) L (O.toSubgroup.index * (X.g - 1) + 1) ∧ IsGalois L X.T.KK ∧ (∀ σ : X.T.KK ≃ₐ[L] X.T.KK, ∃ d ∈ O, ∀ a, σ a = X.T.af d a) ∧
  (∀ a, a ∈ L ↔ ∀ d ∈ O, X.T.af d a = a) ∧ (∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∀ y, ∃ u ∈ L, V.valuation y = V.valuation u) ∧ ∀ χ : O.toSubgroup →* Qb p, IsLocallyConstant χ → ∃ y ≠ 0, ∀ d : O.toSubgroup, X.T.af d y = χ d • y
def GoodLayerClassesUnramified : Prop := CurvesPositiveChar.ForallCurveWithGoodReduction fun p _ g F _ _ v _ L _ => ∀ l (R : F → Prop), l.Prime → l ≠ p → (∀ f, R f ↔ v f = 1 ∧ ∀ W, CurveTowers.G.IsSpecialFibrePoint₂ p v W → ∃ u ∈ L, W.valuation f = W.valuation u ^ l) →
  (∀ f ∈ L, v f = 1 → (∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∃ u ∈ L, V.valuation f = V.valuation u ^ l) → R f) ∧ ∀ f : Fin (2 * g + 1) → L, (∀ i, R (f i)) → ∃ (n : _ → ℕ) (h : L), (∃ i, ¬ l ∣ n i) ∧ v (∏ i, f i ^ n i - h ^ l : L) < 1
def UnramifiedCoveringsAreTameLayers : Prop := T1.ForallSurfaceTower fun p _ X => ∀ l (D : Subgroup X.P) (O : Subgroup D) (z : D), l.Prime → l ≠ p → D = X.DecompositionSet₂ X.v → IsOpenNormalOfPrimePowerIndex l O → (∀ W (d : D), CurveTowers.G.IsSpecialFibrePoint₂ p X.v W → (∀ a, X.T.af d a ∈ W ↔ a ∈ W) → d ∈ O) →
  (∀ V : OpenNormalSubgroup X.P, ¬ p ∣ V.toSubgroup.index → z.1 ∈ V) → z ∈ O
def ZB' : Prop := T1.ForallSurfaceTower fun p _ X => ∀ N θ c U l, X.IsModelOverPadicField N → X.IsTameGenerator N θ c → X.IsRamifiedLayerDegreeP U → (∀ y, c y ∈ U ↔ y ∈ U) → l.Prime → l ≠ p → ∀ m ≠ 0, ∀ d : U.toSubgroup,
  ∃ (O : Subgroup U.toSubgroup) (y y' : U.toSubgroup), IsOpenNormalOfPrimePowerIndex l O ∧ y'.1 = (c ^ (m : ℕ)) y ∧ y'⁻¹ * (d * y * d⁻¹) ∉ O
def SpecialFibreImplications : Prop := (CurvesPositiveChar.ReductionBasicStatement → CurvesPositiveChar.HS → CurvesPositiveChar.ReductionExists → CurvesPositiveChar.ReductionPointsAndForms → CurvesPositiveChar.ReductionDivisorsAndGenus → CurvesPositiveChar.TorsionRank → GoodLayerClassesUnramified) ∧ (GoodLayerClassesUnramified → DecompositionFieldImmediate → TowerLayersStatement → InertiaProPTameLayersGood → UnramifiedCoveringsAreTameLayers) ∧ (PointsHaveParameterAndValues → TowerLayersStatement → InertiaProPTameLayersGood → VanishingCycleExists → UnramifiedCoveringsAreTameLayers → RamifiedPointExists) ∧ (FixedClassOrdersAtSpecialPoint → TowerLayersStatement → RamifiedPointExists → H9 → ZB') ∧ (DecompositionFieldImmediate → TowerLayersStatement → TameGeneratorStatement)
end ProPGrothendieck.MotivicMarkedExtensions.T1.Z
