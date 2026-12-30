import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.FormDivisibilityDefs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.OperatorKind
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModulusChange.AdmissibleModulus
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b b' m : ℕ} {S T : D.K.Lev} {X : Ctx W A}
  {𝔭 J : Ideal (PlainUniversalRingEmpty (OO W) D n)}

theorem named [Algebra (ArtinSoluble.L.Op.Witt p) W] [MC.Ints p W] [MC.Fits p W] (𝔷 : Purity₃.ZetaOperatorFamily X.𝔱) (hZ : X.Z = fun n S => (𝔷.zetaAlphabet true S).set n) (j : 𝔷.J) (d : Bool) :
    IsZetaOperatorOfKind 𝔷 (some j, d) (cond d (𝔷.𝔬 j).patchedTheta.dual (𝔷.𝔬 j).patchedTheta) ((𝔷.𝔬 j).kind W d) := by
  refine ⟨hZ, nofun, fun _ _ _ => by cases d <;> rfl, rfl, rfl, ?_⟩
  filter_upwards [high_le far_isLevel, show ∀ᶠ S in high A, S.Large from mem_inf_of_right (mem_principal_self _)] with S ⟨_, dp⟩ hS T l h
  exact Purity₃.ZetaOperatorFamily.reg_prim dp hS l h d

end ArtinAllFields.EF.Rat.CompressionFaces
