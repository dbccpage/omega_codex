import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.TreeAndCurves

namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open Multiplicative AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup
def MultiplierAndInnerOnVertexGroups : Prop := ForallSurfaceGroups fun p _ Y => ∀ τ (s : MulAut Y.Q) q u, A.IsInfiniteTwistedPairMultiplier τ s q u → IsOfFinOrder (u / q) ∧ ∃ (k : ℕ) (G : CuspidalGraphOfGroups Y.Q k 0), 0 < k ∧ G.Good p (nl _) Y.g ∧ ∃ n ≠ (0 : ℕ),
  (∀ v, ∃ f, ∀ d ∈ G.D v, (τ (ofAdd 1) ^ n) d = f * d * f⁻¹) ∧ ∀ e, ConjCyc (G.c e) ((s ^ n) (G.c e))
end ProPGrothendieck.SO.SurfaceGraphMultiplier
