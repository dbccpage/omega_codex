import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.LevelsAndSemigroups
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.LocalComponents
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.SphericalLine
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.HalvesOfSplitPlaces
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
open AdelicMatching InertHeckeOperators
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
def ExistsIwahoriLevel : Prop := SmallLevelFixedVectors → FX → Soft → InertPointwiseMatching → InertHeckeMultiplicativity → ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (𝔅 : Type) [Ring 𝔅]
  [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅)
  (W : UnitaryTraceComparison.Half E), UnitaryLift.Unr E → 1 ≤ n → ∀ (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) N, IsSmoothAdmissibleUnitarisable M → IsIrreducibleSubrepresentation M N → ∀ X : Finset (Pl E),
  ∃ (u : Pl E) (hu : u ∉ Z.SB) (L : FrameLevel₂ Z), u ∈ W.W ∧ u ∉ X ∧ L.Jw u = (AutomorphicRepresentationsGL.Iw u _).comap (Z.gl hu) ∧ LvT L ∅ ∧
    N ⊓ fx M L.U ≠ ⊥
def IsolationByFinitelyManyPlaces : Prop := LocalGlobalInputs₂ → AbstractAscent → FX → ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (𝔅 : Type) [Ring 𝔅]
  [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅)
  c a MG MH I a₀ m s, UnitaryLift.Unr E → 1 ≤ n → IdAll Z c MG MH I a₀ → UnitsSideCuspidalDecomposition Z a MH I m s →
  ∀ (W : UnitaryTraceComparison.Half E), (c : Set (Pl E)) ⊆ W.W → ∀ (Pi : Cusp E (Fin (2 * n + 1))) N₀ k, Coh a Pi → IsIrreducibleSubrepresentation MH N₀ →
  HasCuspFormFiniteComponents Z MH N₀ Pi → ThSt MH N₀ k → (∃ y ∈ N₀, k y ≠ 0) → (∀ w ∈ c, AutomorphicRepresentationsGL.SC (Pi.loc w)) →
  ∀ ρ : ∀ w : Pl E, Rp (LocalisedAlgebra 𝔅 w)ˣ, (∀ w hw, ρ w = Z.pull hw (Pi.loc w)) → (∀ w ∈ Z.SB, IsJacquetLanglandsSupercuspidal (n := n) (ρ w) (Pi.loc w)) →
  ∀ z : NonsplitPlace E → Fin n → ℂˣ, (∀ v, Neg (z v) ∧ AutomorphicRepresentationsGL.HeckeM (Pi.loc (chosenPlaceAbove₂ v.1).1) (uEig (z v))) →
  ∀ L₀ : FrameLevel₂ Z, (∀ v, L₀.Jv v = IntegralLevelSubgroup n v) → ∀ (B : Finset (Pl E)) (u : Pl E), (∀ w ∈ B, w ∈ W.W) → u ∉ B → c ⊆ B →
  (∀ w ∈ Z.SB, w ∈ W.W → w ∈ B) → ∃ (S : Finset (Pl E)) (T : Finset (NonsplitPlace E)) (L : FrameLevel₂ Z), B ⊆ S ∧ (∀ w ∈ S, w ∈ W.W) ∧ u ∉ S ∧
    LvT L T ∧ (∀ w ∈ W.W, L.Jw w = L₀.Jw w) ∧ (∀ v ∉ T, L.Jv v.1 = IntegralLevelSubgroup n v.1) ∧
    (∀ N, IsIrreducibleSubrepresentation MH N → (∃ k, ThSt MH N k ∧ ∃ y ∈ N, k y ≠ 0) → (∀ w ∈ S, IsUnitsLocalComponent MH N w (ρ w)) →
      N ⊓ gen MH L.J (ΛT Z T) id (χT Z T z) ≠ ⊥ → HasCuspFormFiniteComponents Z MH N Pi) ∧
    ∀ N, IsIrreducibleSubrepresentation MG N → (∀ w ∈ S, IsSplitLocalComponent₂ MG N w (ρ w)) → N ⊓ gen MG L.U (ΛT Z T) nF (χT Z T z) ≠ ⊥ →
      IsBaseChangeOfConstituent Z a MG N Pi ∧ IsSphericalAtNonsplitPlaces Z MG N
end UnitaryBaseChange.UnitaryDescentAscent
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
open AdelicMatching InertHeckeOperators
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
def DescentFirstClause : Prop := SeparationProjectorNonvanishing → ExistsTypeProjector → ExistsIwahoriLevel → LocalGlobalInputs₂ → ForallUnitaryBaseChangeData fun E _ _ _ n _ _ _ _ _ _ Z c a MG _ a₀ l =>
  (∃ N, IsIrreducibleSubrepresentation MG N ∧ ScOn Z c MG N ∧ TyA Z MG N) → l ≠ 0
end UnitaryBaseChange.UnitaryDescentAscent
end
end
