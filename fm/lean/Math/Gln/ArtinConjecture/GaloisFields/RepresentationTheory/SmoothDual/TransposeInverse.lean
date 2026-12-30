import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.LocalZetaIntegral
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TransposeInverse.HarishChandraDual
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix
noncomputable section
namespace ArtinGaloisProofs.InverseTransposeDual
open ArtinGalois.Fam (inverseTransposeHom₄ IsThTw)

theorem inverseTranspose_inverseTranspose₄ {n : ℕ} {R : Type} [CommRing R] (g : GL (Fin n) R) : inverseTransposeHom₄ (inverseTransposeHom₄ g) = g :=
  Units.ext (Matrix.ext fun _ _ => rfl)

theorem continuous_inverseTranspose₃ {x : LocalCorrespondence.LF} {n : ℕ} : Continuous (fun g : x.G n => inverseTransposeHom₄ g) :=
  Units.continuous_iff.2 ⟨(Units.continuous_val.comp continuous_inv).matrix_transpose,
    Units.continuous_val.matrix_transpose⟩

def thTw {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) : LocalCorrespondence.Irr x n where
  V := σ.V
  π := σ.π.comp inverseTransposeHom₄
  smooth a := (σ.smooth a).preimage continuous_inverseTranspose₃
  irr := by
    have := σ.irr
    refine (OrderIso.isSimpleOrder_iff (β := Subrepresentation σ.π)
      { toFun := fun S => ⟨S.toSubmodule, fun g v hv => by
          simpa [inverseTranspose_inverseTranspose₄] using S.apply_mem_toSubmodule (inverseTransposeHom₄ g) hv⟩
        invFun := fun S => ⟨S.toSubmodule, fun g v hv => S.apply_mem_toSubmodule (inverseTransposeHom₄ g) hv⟩
        left_inv := fun S => rfl
        right_inv := fun S => rfl
        map_rel_iff' := Iff.rfl }).2 inferInstance

theorem exists_dual {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) : ∃ τ : LocalCorrespondence.Irr x n, σ.IsDual τ :=
  ⟨thTw σ, ArtinGaloisProofs.GelfandKazhdanDual₂.isDual_of_transposeInverse_twist x n σ (thTw σ) ⟨LinearEquiv.refl ℂ σ.V, fun _ _ => rfl⟩⟩

end ArtinGaloisProofs.InverseTransposeDual

theorem ArtinGalois.AutomorphicHeckeAnalysis.LocalRankinSelbergPieces.dualEx_holds : ArtinGalois.AutomorphicHeckeAnalysis.LocalRankinSelbergPieces.DualEx := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalRankinSelbergPieces.DualEx ArtinGalois.SliceCentralCharacter.ForallGlobalChoices ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intros
  beta_reduce
  intros
  exact ArtinGaloisProofs.InverseTransposeDual.exists_dual _
