import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Towers.PointsAtClassesStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.LocalTheoremStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.Generators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Classes.Statements

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceTowers.TowerPointsAtClasses₃
open AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.TowerFormsPoints
open AbsoluteGrothendieck.L0 (Qb form)
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0 (CtxAtEveryPrime ModAtEveryPrime PtAtEveryPrime)
variable (p : ℕ) [Fact p.Prime]

def AlgebraicFormsSpanAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), (ClosedSurfaceGroupGalois.L0.PtAtEveryPrime.AlgAtEveryPrime z) A → M.IsFull →
    SpnAtEveryPrime A M.V fun (j : Fin (M.d + 1)) (v : X.F) => form (z.c j) (M.ab v)

def HyperplanePointGivesBlockAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (T : PreAtEveryPrime A) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC), (ClosedSurfaceGroupGalois.L0.PtAtEveryPrime.AlgAtEveryPrime z) A →
    (∀ j : Fin (M.d + 1), T.IsFormOfHom₂ M.V (fun v : X.F => form (z.c j) (M.ab v)) (g j)) → g ≠ 0 →
    GensAtEveryPrime T.toPre0AtEveryPrime M.V B U → z.Grp U → IsTowerGaussFieldEmbeddingAtEveryPrime T.toPre0AtEveryPrime z.G io → ∑ j : Fin (M.d + 1), z.G.θ j * io (g j) = 0 →
    ∃ (x : z.G.CC) (q : z.G.De → X.F), z.Cl x ∧ IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io q ∧
      z.eta x = - z.G.hy (fun δ : z.G.De => M.ab (q δ))

def ClassPointsOfHypothesesAtEveryPrime : Prop := AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.CrossedGroupDataExistAtEveryPrime p → AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.ClassesOfPointAtEveryPrime p → AlgebraicFormsSpanAtEveryPrime p → HyperplanePointGivesBlockAtEveryPrime p →
    ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X), ClosedSurfaceClasses.L0.HasUniformSymmetricWeightsAtEveryPrime p X → PtsAtEveryPrime A

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceTowers.TowerPointsAtClasses₃
