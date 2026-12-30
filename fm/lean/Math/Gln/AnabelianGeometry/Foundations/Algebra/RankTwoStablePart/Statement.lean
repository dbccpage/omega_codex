import Gln.AnabelianGeometry.Foundations.Algebra.WordCompression.WordImage

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

def IdempotentGapWordStablePart : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X → ∀ om : TeichmullerMapData X.k p,
    (TargetPolynomialModel X om).IsNonemptyWordModel → ∀ u : List (SiV X), u ≠ [] → (∀ d ∈ u, d ∈ GapLetters X) →
    (∀ x : (BaseWittLevelRing X om 1)[X], x ∈ (TargetPolynomialModel X om).L 1 → PolyWordOperator X om 1 u (PolyWordOperator X om 1 u x) = PolyWordOperator X om 1 u x) →
    Module.finrank (BaseWittLevelRing X om 1) (WordImageLattice X om 0 u) = 2 →
    TruncatedWittModel.StabOn ((TargetPolynomialModel X om).ModelWordOperator 1 u) ((TargetPolynomialModel X om).L 1) = SpanXXSq (BaseWittLevelRing X om 1) ∧
      ∀ y ∈ SpanXXSq (BaseWittLevelRing X om 1), PolyWordOperator X om 1 u y = y

end Hzk
end G
end PadicSections
