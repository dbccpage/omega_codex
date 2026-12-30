import Gln.AnabelianGeometry.Foundations.Statements.Places.SmallerCurve
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.UnramifiedRecursion
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.Statement
import Gln.AnabelianGeometry.Foundations.Algebra.PadicExponents.ModularPowers

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots CharacterSumRootsModLevel EulerProductAndPowerSums KummerReductionSourceData

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

def P3b : Prop := ForallPlaceCurvePairData fun p l _ _ _ _ _ 𝒪 r₀ θ X Y C a => ∀ jj w B (W : CharacterSumRootsModLevel.LinePointClassData X.F) ξ, IsLineWithRationalCusps p Y a w ξ → Adt p l 𝒪 r₀ θ X Y C jj w B W ξ → CharacterSumRootsModLevel.HypT W p

def SUnitBasisAndClassGroupBound : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (X : Cv K) (S : Set (ValuationSubring X.F)), FiniteDimensional K X.F → S.Finite → (∃ v ∈ S, v ≠ ⊤) →
  (∃ (ρ : ℕ) (g : Fin ρ → X.F), (∀ j, g j ≠ 0 ∧ IsSUnitOnCurve X S (g j)) ∧ (∀ e : Fin ρ → ℤ, ∏ j, g j ^ e j = 1 → e = 0) ∧
    ∀ u, IsSUnitOnCurve X S u → ∃ (c : kF (K := K) p) (n : Fin ρ → ℤ), u = c * ∏ j, (g j : HE.Cl K) ^ n j) ∧ ∃ h : ℕ, 1 ≤ h ∧ ∀ (m : ℕ) (u : X.F), u ≠ 0 →
      (∀ v ∉ S, ∃ z : X.F, v.valuation u = v.valuation z ^ (m * h)) → ∃ z : X.F, IsSUnitOnCurve X S ((u : HE.Cl K) * (z : HE.Cl K) ^ m)

def KummerClassOfUnit₂ : Prop := ForallPlaceCurvePairData fun p l _ _ K _ _ _ _ _ X Y C _ => ∀ S (ρ : ℕ) (g : Fin ρ → X.F) f, S.Finite → X.S ⊆ insert ⊤ S → (∀ j, g j ≠ 0) → (∀ u, IsSUnitOnCurve X S u →
  ∃ (c : kF (K := K) p) (n : Fin ρ → ℤ), u = c * ∏ j, (g j : HE.Cl K) ^ n j) → IsSUnitOnCurve Y Y.S f → ∃ κ : Fin ρ → ℤ_[l], ∀ e, KummerCharactersAgreeUpToPower p l C e f (∏ j, (g j : HE.Cl K) ^ (κ j).appr e) 1

def CompatibleExponentGluing : Prop := ∀ (l q : ℕ) [Fact l.Prime] (κ : ℤ_[l]) (x : ℕ → ℤ), 2 ≤ q → ∃ s : ∀ n, ZMod (q ^ n - 1), CharacterSumRootsModLevel.IsCompatibleAtPrimePowerLevels l (fun n => q ^ n - 1) s ∧ ∀ i e r : ℕ, r.Prime →
  r ^ e ∣ q ^ l ^ i - 1 → ((r : ℤ) ^ e ∣ ((s (l ^ i)).val : ℤ) - if r = l then (κ.appr e : ℤ) else x r)

def KlOf : Prop := SUnitBasisAndClassGroupBound → KummerClassOfUnit₂

def SeriesOnCoversReductionOne : Prop := SUnitBasisAndClassGroupBound → KummerClassOfUnit₂ → CompatibleExponentGluing → P2s → P3a

def UnqOf : Prop := CompatibleExponentGluing → InfinitelyManyPrimesDividingPowers → P3b → CharacterSumRootsModLevel.ExponentDifferenceShapeExists → ModularPowersInfinitelyManyPrimes → Unq

def P3s : Prop := ForallPlaceCurvePairData fun p l _ _ K _ _ 𝒪 r₀ θ X Y C a => ∀ jj w B (W : CharacterSumRootsModLevel.LinePointClassData X.F) ξ, IsLineWithRationalCusps p Y a w ξ → Adt p l 𝒪 r₀ θ X Y C jj w B W ξ → ∀ Z : Cv K,
  FiniteDimensional K Z.F → Z.S.Finite → X.F ≤ Z.F → ∀ (i a₀ : ℕ) (t t' : List (Fin W.τ)), 1 ≤ a₀ → t.length = t'.length → ∃ (a' : ℕ) (Z' Y' : Cv K), a₀ ∣ a' ∧
    Ext p Z Z' a' ∧ Ext p Y Y' a' ∧ Ser p Z' Y' a' (((t.map (cl X W · i)).prod / (t'.map (cl X W · i)).prod) ^ W.M₀)
      (((t.map fun s => ln w (ξ s)).prod / (t'.map fun s => ln w (ξ s)).prod) ^ W.M₀) (W.q ^ l ^ i)

def SeriesOnCoversReductionTwo : Prop := P3s → S2H → P3b

def UnramifiedRecursionOnCoversReduction : Prop := FrobeniusElementsExist₃ → EulerProductLogDerivative → RtX → Fx → PadicRootOfUnityOrderBound → ExactRootsFiniteFieldLemma → PadicSeriesMultisetLemma → PlacesVersusPointsComparison → S2H


end AffineCurveCorrespondences
end G
end PadicSections
