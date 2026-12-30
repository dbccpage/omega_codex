import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.MovedGeneratorStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.Calculus

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.A (dw)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
def sz1 {R : Type} [CommRing R] {k : ℕ} (o : Fin k) : FreeMagma {c // c ≠ o} → Fin k → FreeAlgebra R (Fin k)
  | .of a => fun c => if c = a then .ι R o else if c = o then .ι R a.1 else 0
  | .mul v w => fun c => dw (fun d => sz1 o v d * .ι R d - .ι R d * sz1 o v d) (sz1 o w c) - dw (fun d => sz1 o w d * .ι R d - .ι R d * sz1 o w d) (sz1 o v c) - (sz1 o v c * sz1 o w c - sz1 o w c * sz1 o v c)
def IsGoodBracketMovePoint {C n : Type} [Field C] [Fintype n] [DecidableEq n] {k : ℕ} (o : Fin k) (i : ℕ) (Y : Fin k → Matrix n n C) : Prop := (∀ Z, (∀ c, Z * Y c = Y c * Z) → ∃ s, Z = scalar n s) ∧
  (∀ A, (A = ∑ c, Y c ∨ A ∈ Set.range Y) → LinearIndependent C fun m : Fin (Fintype.card n) => A ^ (m : ℕ)) ∧ ∀ ζ : Fin k → Matrix n n C, ∑ c, ⁅ζ c, Y c⁆ = 0 →
    ((∀ v w, i < v.length → i < w.length → ∀ y, (y = du Y fun c => ⁅ζ c, Y c⁆) → (∑ c, (y c * ⁅FreeAlgebra.lift C y (sz1 o v c), FreeAlgebra.lift C y (sz1 o w c)⁆).trace).snd = 0) → ∃ Z, ∀ c, ⁅ζ c - Z, Y c⁆ = 0) ∧
    ζ ∈ Submodule.span C {η | (∃ Z, ∀ c, ⁅η c - Z, Y c⁆ = 0) ∨ ∃ v, i < v.length ∧ η = FreeAlgebra.lift C Y ∘ sz1 o v}
def BracketSymbolsAreGradients : Prop := ∀ (C n : Type) [Field C] [Fintype n] [DecidableEq n] (k : ℕ) (o : Fin k) (Y η : Fin k → Matrix n n C) v w, ∑ c, ⁅FreeAlgebra.lift C Y (sz1 o v c), Y c⁆ = 0 ∧
  (∑ c, (du Y η c * ⁅FreeAlgebra.lift C (du Y η) (sz1 o v c), FreeAlgebra.lift C (du Y η) (sz1 o w c)⁆).trace).snd = -∑ c, (η c * FreeAlgebra.lift C Y (sz1 o (v * w) c)).trace
def GoodMovePointExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : Type) [Fintype n] [DecidableEq n] [Nontrivial n] (k i : ℕ) (o : Fin k), 3 ≤ k → ∃ Y : Fin k → Matrix n n ℂ_[p], IsGoodBracketMovePoint o i Y ∧ ∀ c l m, ‖Y c l m‖ ≤ 1
def SZ1 : Prop := ForAllMarkedLineFrames fun p _ X M => (∀ (w : WordCombination X) c f, HasGeometricDecay f → ev w f (M.x c) = 0) ∧ ∀ v w, ∃ (a : ℚ_[p]) (t : WordCombination X) (δ : X.I → GeneratorFreeAlgebra₂ X), a ≠ 0 ∧ HasOrderWithLeadingTerm t ((v * w).length - 1) δ ∧
  ∀ c, δ (M.e (.inl c)) = 0 ∧ δ (M.e (.inr c)) = a • FreeAlgebra.lift ℚ_[p] (fun d => FreeAlgebra.ι ℚ_[p] (M.e (.inl d))) (sz1 M.o (v * w) c)
def BracketLeadingTerm : Prop := ForAllMarkedLineFrames fun p _ X M => ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (α : X.Q →* Matrix n n (PS p Unit)) i Y, IsIntegralFamily₂ α → (∀ c, α (M.z (.inr c)) = 1 ∧
  α (M.z (.inl c)) = 1 + (MvPowerSeries.X () : PS p Unit) • (Y c).map MvPowerSeries.C) → IsGoodBracketMovePoint M.o (i + 1) Y → M.Gd α i
def BracketSymbolImplications : Prop := (LogarithmConvergenceBounds₂ → WordsAreLogarithmCombinations₂ → FamiliesFromGenerators₂ → K0 → StableNormalLevels → BoundedOrbitDichotomy) ∧ (LieWordsAgainstMatrix → BracketSymbolsAreGradients → GoodMovePointExists) ∧ (LogarithmConvergenceBounds₂ → K0 → FamiliesFromGenerators₂ → SZ1 ∧ (SZ1 → FramingIndependence) ∧ (SZ1 → FramingIndependence → BracketLeadingTerm ∧ GoodnessSpecialisation)) ∧ (FamiliesFromGenerators₂ → GoodMovePointExists → BracketLeadingTerm → GoodnessSpecialisation → GoodThickeningExists) ∧ (LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → K0 → FamilyOperatorExists → OperatorCommutesWithWords → KX → OperatorDifferentialVanishes) ∧
  (FamiliesFromGenerators₂ → FamilyOperatorExists → KX → OperatorDifferentialVanishes → GoodThickeningExists → OperatorKillsTraces) ∧ (LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → FamilyOperatorExists → LayerCohomologyBasis → TraceKillingKillsHoms) ∧ (LogarithmConvergenceBounds₂ → TT) ∧ (FamiliesFromGenerators₂ → MovedFamilyDerivationProperty ∧ MarkedInducedFamilyExists) ∧ (LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → GoodThickeningExists → BoundedOrbitDichotomy → MovedFamilyDerivationProperty → MarkedInducedFamilyExists → MarkedLoopsGood) ∧ (LayerCohomologyBasis → TwoRamifiedPoints) ∧ (FamilyOperatorExists → StableNormalLevels → LayerCohomologyBasis → AV → TwoRamifiedPoints → VanishingTracesOperatorProperty) ∧
  (FamiliesFromGenerators₂ → FamilyOperatorExists → JordanDecomposition₂ → LayerCohomologyBasis → TraceVanishingOfRigid → OperatorKillsTraces → TraceKillingKillsHoms → TT → MarkedLoopsGood → VanishingTracesOperatorProperty → MarkedLineWeightsZeroOne) ∧ (StableNormalLevels → LayerCohomologyBasis → SectionOperators → MarkedLineWeightsZeroOne → FramesAndWeightsAtPoint) ∧ (BasePointsGroupTheoretic → FramesAndWeightsAtPoint → NodeFourPointClassSplits → NonsplittingPointExists → LocalCurveComparison → SurfaceActionLimitTower.HyperbolicOneFibreCriterion → SurfaceActionLimitTower.GenusZeroDenseImageCriterion)
end ProPGrothendieck.SurfaceGroupOuterActions.K
