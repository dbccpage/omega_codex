import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerPoints.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Generators

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Pt
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.ClosedSurfaceTowers.TowerFormsPoints
open AbsoluteGrothendieck.L0 (Qb form)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (CtxAtEveryPrime ModAtEveryPrime PtAtEveryPrime)
variable (p : ℕ) [Fact p.Prime]

def AlgebraicFormsSpanAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), z.Alg A → M.IsFull →
    SpnAtEveryPrime A M.V fun (j : Fin (M.d + 1)) (v : X.F) => form (z.c j) (M.ab v)

def HyperplanePointGivesBlockAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (T : PreAtEveryPrime A) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC), z.Alg A →
    (∀ j : Fin (M.d + 1), T.IsDifferentialFormOf M.V (fun v : X.F => form (z.c j) (M.ab v)) (g j)) → g ≠ 0 →
    GensAtEveryPrime T.toPre0AtEveryPrime M.V B U → z.Grp U → IsEmbeddingOverConstantsAtEveryPrime T.toPre0AtEveryPrime z.G io → ∑ j : Fin (M.d + 1), z.G.θ j * io (g j) = 0 →
    ∃ (x : z.G.CC) (q : z.G.De → X.F), z.Cl x ∧ IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io q ∧
      z.eta x = - z.G.hy (fun δ : z.G.De => M.ab (q δ))

def ClassPointsOfHypothesesAtEveryPrime : Prop := AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.ClosedGroupDataExistAtEveryPrime p → AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.ClassesOfPointAtEveryPrime p → AlgebraicFormsSpanAtEveryPrime p → HyperplanePointGivesBlockAtEveryPrime p →
    ∀ (X : BaseAtEveryPrime p) (A : ArithAtEveryPrime X), UniformWeights.HasHodgeTateMetabelianJets p X.ρ → PtsAtEveryPrime A

end AbsoluteGrothendieck.ClosedSurfaceTowers.Pt
