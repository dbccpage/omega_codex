import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnitRoots.KummerElement
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.SeriesOnCovers
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnitRoots.Part03

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences
namespace UnitRootSeriesOnCovers

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots CharacterSumRootsModLevel EulerProductAndPowerSums KummerReductionSourceData

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

def P3b : Prop := ForallPlaceCurvePairData fun p l _ _ _ _ _ 𝒪 r₀ θ X Y C a => ∀ jj w B (W : CharacterSumRootsModLevel.LinePointClassData X.F) ξ, IsLineWithRationalCusps p Y a w ξ → Adt p l 𝒪 r₀ θ X Y C jj w B W ξ → CharacterSumRootsModLevel.HypT W p


def SeriesOnCoversReductionOne : Prop := SUnitBasisAndClassGroupBound → KummerClassOfUnit₂ → CompatibleExponentGluing → P2s → P3a

def UnqOf : Prop := CompatibleExponentGluing → InfinitelyManyPrimesDividingPowers → P3b → CharacterSumRootsModLevel.ExponentDifferenceShapeExists → ModularPowersInfinitelyManyPrimes → Unq


def P3s : Prop := ForallPlaceCurvePairData fun p l _ _ K _ _ 𝒪 r₀ θ X Y C a => ∀ jj w B (W : CharacterSumRootsModLevel.LinePointClassData X.F) ξ, IsLineWithRationalCusps p Y a w ξ → Adt p l 𝒪 r₀ θ X Y C jj w B W ξ → ∀ Z : Cv K,
  FiniteDimensional K Z.F → Z.S.Finite → X.F ≤ Z.F → ∀ (i a₀ : ℕ) (t t' : List (Fin W.τ)), 1 ≤ a₀ → t.length = t'.length → ∃ (a' : ℕ) (Z' Y' : Cv K), a₀ ∣ a' ∧
    Ext p Z Z' a' ∧ Ext p Y Y' a' ∧ Ser p Z' Y' a' (((t.map (cl X W · i)).prod / (t'.map (cl X W · i)).prod) ^ W.M₀)
      (((t.map fun s => ln w (ξ s)).prod / (t'.map fun s => ln w (ξ s)).prod) ^ W.M₀) (W.q ^ l ^ i)

def SeriesOnCoversReductionTwo : Prop := P3s → S2H → P3b

end UnitRootSeriesOnCovers
end AffineCurveCorrespondences
end G
end PadicSections
