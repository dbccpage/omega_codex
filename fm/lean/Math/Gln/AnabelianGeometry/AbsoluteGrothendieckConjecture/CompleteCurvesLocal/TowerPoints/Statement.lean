import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Generators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Pt
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints
open AbsoluteGrothendieck.L0 (Qb form)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Ctx Mod Pt)
variable (p : ℕ) [Fact p.Prime]

def AlgebraicFormsSpan : Prop := ∀ (X : Ctx p) (A : Arith X.toBase) (M : Mod X) (z : Pt M), z.Alg A → M.IsFull →
    Spn A M.V fun (j : Fin (M.d + 1)) (v : X.F) => form (z.c j) (M.ab v)
def HyperplanePointGivesBlock : Prop := ∀ (X : Ctx p) (A : Arith X.toBase) (T : Pre A) (M : Mod X) (z : Pt M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC), z.Alg A →
    (∀ j : Fin (M.d + 1), T.IsDifferentialFormOf M.V (fun v : X.F => form (z.c j) (M.ab v)) (g j)) → g ≠ 0 →
    Gens T.toPre0 M.V B U → z.Grp U → IsEmbeddingOverConstants T.toPre0 z.G io → ∑ j : Fin (M.d + 1), z.G.θ j * io (g j) = 0 →
    ∃ (x : z.G.CC) (q : z.G.De → X.F), z.Cl x ∧ IsPt T.toPre0 M.V z.G io q ∧
      z.eta x = - z.G.hy (fun δ : z.G.De => M.ab (q δ))
def ClassPointsOfHypotheses : Prop := AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.ClosedGroupDataExist p → AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.ClassesOfPoint p → AlgebraicFormsSpan p → HyperplanePointGivesBlock p →
    ∀ (X : Base p) (A : Arith X), UniformWeights.HasHodgeTateMetabelianJets p X.ρ → Pts A

end AbsoluteGrothendieck.ClosedSurfaceTowers.Pt
