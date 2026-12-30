import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.Notation.Part03
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Classes.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.LocalTheoremStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.Generators

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceTowers.TowerPointsAtClasses₃
open AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.TowerFormsPoints
open AbsoluteGrothendieck.L0 (Qb form)
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0 (Ctx Mod Pt)
variable (p : ℕ) [Fact p.Prime]

def AlgebraicFormsSpan : Prop := ∀ (X : Ctx p) (A : Arith X.toBase) (M : Mod X) (z : Pt M), (ClosedSurfaceGroupGalois.L0.Pt.Alg z) A → M.IsFull →
    Spn A M.V fun (j : Fin (M.d + 1)) (v : X.F) => form (z.c j) (M.ab v)
def HyperplanePointGivesBlock : Prop := ∀ (X : Ctx p) (A : Arith X.toBase) (T : Pre A) (M : Mod X) (z : Pt M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC), (ClosedSurfaceGroupGalois.L0.Pt.Alg z) A →
    (∀ j : Fin (M.d + 1), T.IsFormOfHom₂ M.V (fun v : X.F => form (z.c j) (M.ab v)) (g j)) → g ≠ 0 →
    Gens T.toPre0 M.V B U → z.Grp U → IsTowerGaussFieldEmbedding T.toPre0 z.G io → ∑ j : Fin (M.d + 1), z.G.θ j * io (g j) = 0 →
    ∃ (x : z.G.CC) (q : z.G.De → X.F), z.Cl x ∧ IsPt T.toPre0 M.V z.G io q ∧
      z.eta x = - z.G.hy (fun δ : z.G.De => M.ab (q δ))
def ClassPointsOfHypotheses : Prop := AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.CrossedGroupDataExist p → AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0.ClassesOfPoint p → AlgebraicFormsSpan p → HyperplanePointGivesBlock p →
    ∀ (X : Base p) (A : Arith X), ClosedSurfaceClasses.L0.HasUniformSymmetricWeights p X → Pts A

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceTowers.TowerPointsAtClasses₃
