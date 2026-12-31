import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibreCurve

noncomputable section
namespace ProPGrothendieck.FibreSums
open IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (S : Set X.Ω) (l : X.Au → ℤ_[p])
def la (V : X.ValuationRings) (σ : padicAbsGaloisGroup p) : ℤ_[p] := Classical.epsilon fun a => ∃ s ∈ X.PointwiseFixingSubgroup S, s • V = V ∧ X.res s = σ ∧ l s = a
def AreConjugatePlaces (V W : X.ValuationRings) : Prop := ∃ s ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃), s • V = W
def HasDivisorDifference {I J : Type} (f : X.Ω) (y : I → X.ValuationRings) (z : J → X.ValuationRings) : Prop := f ∈ adjoin (Qb p) S ∧ f ≠ 0 ∧ (∀ i, IsPlaceTrivialOnConstants ℚ_[p] (y i)) ∧ (∀ j, IsPlaceTrivialOnConstants ℚ_[p] (z j)) ∧
  ∀ W u, IsPlaceTrivialOnConstants ℚ_[p] W → IsUniformiserIn X (adjoin (Qb p) S) W u → W.valuation (f * u ^ {j | AreConjugatePlaces S (z j) W}.ncard) = W.valuation (u ^ {i | AreConjugatePlaces S (y i) W}.ncard)
def HasBoundedValueDegree (Y : Set X.ValuationRings) : Prop := ∀ f ∈ adjoin (Qb p) S, ∃ d, ∀ W ∈ Y, f ∈ W → (minpoly ℚ_[p] (X.ev W f)).natDegree ≤ d
end
def ForAllFiniteSetsAndCharacters (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p), Set X.Ω → (X.Au → ℤ_[p]) → Prop) : Prop := ForAllClosedCurveFields fun p _ X => ∀ (S : Set X.Ω) (l : X.Au → ℤ_[p]), S.Finite → adjoin (Qb p) S ≠ ⊥ →
  (∀ s ∈ X.PointwiseFixingSubgroup S, ∀ s' ∈ X.PointwiseFixingSubgroup S, l (s * s') = l s + l s') → (∀ ε > 0, ∃ R : Set X.Ω, R.Finite ∧ ∀ s ∈ X.PointwiseFixingSubgroup R, ‖l s‖ ≤ ε) → T p X S l
def O0 : Prop := ForAllFiniteSetsAndCharacters fun p _ X S l => ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → (∀ s ∈ X.PointwiseFixingSubgroup S, s • V = V → la S l V (X.res s) = l s) ∧ ∀ W, AreConjugatePlaces S V W → la S l V = la S l W
def O1 : Prop := ForAllFiniteSetsAndCharacters fun p _ X S l => ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → ∃ (A : Finset X.Ω) (ε : ℝ), 0 < ε ∧ (∀ f ∈ A, f ∈ adjoin (Qb p) S ∧ f ∈ V) ∧
  ∀ W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] W → (∀ f ∈ A, f ∈ W ∧ ‖X.ev W f - X.ev V f‖ < ε) → la S l V =ᶠ[𝓝 1] la S l W
def O2 : Prop := ForAllFiniteSetsAndCharacters fun _ _ X S l => ∀ (I J : Type) [Fintype I] [Fintype J] f (y : I → X.ValuationRings) (z : J → X.ValuationRings), HasDivisorDifference S f y z → ∑ i, la S l (y i) =ᶠ[𝓝 1] ∑ j, la S l (z j)
def O3 : Prop := ForAllFiniteSetsAndCharacters fun p _ X S _ => ∀ V W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → IsPlaceTrivialOnConstants ℚ_[p] W → ∃ (g : ℕ) (Y : Set X.ValuationRings), HasBoundedValueDegree S Y ∧ ∀ k : ℕ, ∃ (f : X.Ω) (y : Fin g → X.ValuationRings), (∀ i, y i ∈ Y) ∧
  HasDivisorDifference S f (Sum.elim y fun _ : Fin k => W) (Sum.elim (fun _ : Fin g => W) fun _ : Fin k => V)
def O4 : Prop := ForAllFiniteSetsAndCharacters fun p _ X S _ => ∀ (𝒰 : Ultrafilter ℕ) (y : ℕ → X.ValuationRings), (∀ k, IsPlaceTrivialOnConstants ℚ_[p] (y k)) → HasBoundedValueDegree S (Set.range y) → ∃ W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] W ∧
  ∀ f ∈ adjoin (Qb p) S, f ∈ W → (∀ᶠ k in 𝒰, f ∈ y k) ∧ Tendsto (fun k => X.ev (y k) f) 𝒰 (𝓝 (X.ev W f))
def O5 : Prop := ForAllFiniteSetsAndCharacters fun p _ X S l => ∀ V W : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → IsPlaceTrivialOnConstants ℚ_[p] W → la S l V =ᶠ[𝓝 1] la S l W
def H2CharacterPointIndependent : Prop := SurfaceActionWeightCriterion.ForAllUnramifiedBaseExtensions fun _ _ _ Z W => ∀ V ∈ W.P, ∀ V' ∈ W.P, Z.HoldsNearOne (W.De V) Z.H2 → Z.HoldsNearOne (W.De V') Z.H2
def LogCharacterNonvanishing : Prop := ¬ ForAllFiniteSetsAndCharacters fun _ _ _ S l => ∀ V, la S l V =ᶠ[𝓝 1] 0
def OfO : Prop := (PlaceValuesAndConjugacy → SurfaceActionWeightCriterion.CurveGroupComparison → O0 ∧ O3 ∧ O4) ∧ (PlaceValuesAndConjugacy → SurfaceActionWeightCriterion.CurveGroupComparison → O0 → O2) ∧ (PlaceValuesAndConjugacy → O0 → SurfaceActionWeightCriterion.LC → O1) ∧ (O1 → O2 → O3 → O4 → O5) ∧ (PlaceValuesAndConjugacy → SurfaceActionWeightCriterion.SecondHomologyCharacter → O0 → O5 → H2CharacterPointIndependent) ∧
  (SurfaceActionWeightCriterion.N0 → SurfaceActionWeightCriterion.N1 → SurfaceActionWeightCriterion.DecompositionLocalConj → SurfaceActionWeightCriterion.CurveFibreWeights → SurfaceActionWeightCriterion.WeightsSpreadOverPlaces → H2CharacterPointIndependent → SurfaceActionWeightCriterion.SurfaceActionCore → SurfaceActionLimitTower.OneFibreCurveCriterion) ∧ (SurfaceActionLimitTower.OneFibreCurveCriterion → SurfaceActionLimitTower.OneFibreCriterion ∧ SurfaceActionLimitTower.DenseFibresCriterion ∧ SurfaceActionLimitTower.AllFibresCurvesCriterion)
end ProPGrothendieck.FibreSums
