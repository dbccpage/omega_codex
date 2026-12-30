import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.SemidirectProductTransfer.WeightOneHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.Conjugation

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (Arith)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.Tf
export _root_.AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Tf (tf_Ex)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.Tf
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.Tf.tf_Ex
export _root_.AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Tf.tf_Ex (cj eq i l l_i fst_pair₂ pr r r_i rightCoordPair)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.Tf.tf_Ex


namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.Tf
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (Base)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {G G' : Subgroup (padicAbsGaloisGroup p)} {X X' : Base p}

def semidirectCoordinates (A : AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith X) : tf_Ex (fun τ : A.G1 => A.ρ1 τ) (AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GaloisSemidirectProduct A) where
  l := SemidirectProduct.left
  r := SemidirectProduct.rightHom
  i := SemidirectProduct.inl
  pr a b := ⟨a, b⟩
  fst_pair₂ _ _ := rfl
  rightCoordPair _ _ := rfl
  eq _ _ h1 h2 := SemidirectProduct.ext h1 h2
  l_i _ := rfl
  r_i _ := rfl
  cj e v := SemidirectProduct.ext (by simp) (by simp)

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.SurfaceGroupCrossedProduct.Tf
