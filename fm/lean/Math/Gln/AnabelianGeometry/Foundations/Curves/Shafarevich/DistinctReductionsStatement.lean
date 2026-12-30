import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.IsomorphicReductions

namespace PadicSections.G.ReductionWithoutDefect
open _root_.PadicSections.B _root_.PadicSections.V IsLocalRing PadicSections.G.ShafarevichCurves

def PlacesReduceApart : Prop := ∀ (K : Type) [Field K] [NumberField K] (L : Type) [Field L] [Algebra (AlgebraicClosure K) L]
    (T : Finset L) (D : DegreeOnePlaceMulTable (AlgebraicClosure K) L T) (V V' : HPlace (AlgebraicClosure K) L),
  ForAlmostAllValuationRings fun u : ValuationSubring (AlgebraicClosure K) => ∀ (Fb : Type) (_ : Field Fb) (_ : Algebra (IsLocalRing.ResidueField u) Fb)
    (G : GoodRed (AlgebraicClosure K) u L Fb), IsReductionOfMulTable D G →
    ∀ W : HPlace (IsLocalRing.ResidueField u) Fb, G.RedAt V W → G.RedAt V' W → V = V'

end PadicSections.G.ReductionWithoutDefect
