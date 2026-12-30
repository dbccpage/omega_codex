import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Models
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.GelfandKazhdan
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinGaloisProofs.GelfandKazhdanDual₂
open AutomorphicComparison (Rp GLv)
open ArtinGalois.Fam

section
variable {n : ℕ} {R : Type} [CommRing R]

def reversalMatrix₄ (n : ℕ) (R : Type) [CommRing R] : GL (Fin n) R :=
  ⟨(1 : Matrix (Fin n) (Fin n) R).submatrix Fin.rev id, (1 : Matrix (Fin n) (Fin n) R).submatrix id Fin.rev,
    by ext i j; simp [Matrix.mul_apply, Matrix.one_apply],
    by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single i.rev (fun b _ hb => by
        simp [Matrix.one_apply, show ¬ i = b.rev from fun h => hb (by rw [h, Fin.rev_rev])]) (by simp)]
      simp [Matrix.one_apply]⟩

theorem star_eq (a : GL (Fin n) R) : SymplecticTransfer.starGL a = reversalMatrix₄ n R * inverseTransposeHom₄ a * (reversalMatrix₄ n R)⁻¹ := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  simp [SymplecticTransfer.starGL_val, reversalMatrix₄, inverseTransposeHom₄, Matrix.mul_apply, Matrix.one_apply]
end

theorem gm_star {x : LocalCorrespondence.LF} {n : ℕ} (M : LocalCorrespondence.LocalFieldModel x) (g : GLv (Fin n) M.pt.v) :
    AutomorphicRepresentationsGL.Ld.gm M.c (SymplecticTransfer.starGL g) = SymplecticTransfer.starGL (AutomorphicRepresentationsGL.Ld.gm M.c g) := Units.ext (Matrix.ext fun _ _ => rfl)

theorem isDual_of_transposeInverse_twist (x : LocalCorrespondence.LF) (n : ℕ) (σ σ' : LocalCorrespondence.Irr x n) (h : IsThTw σ σ') : σ.IsDual σ' := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  obtain ⟨e, he⟩ := h
  let P : x.G n := reversalMatrix₄ n x.K
  let Q : σ.V ≃ₗ[ℂ] σ.V :=
    LinearEquiv.ofLinearMap (σ.π P) (σ.π P⁻¹)
      (LinearMap.ext fun v => by simp [← Module.End.mul_apply, ← map_mul])
      (LinearMap.ext fun v => by simp [← Module.End.mul_apply, ← map_mul])
  have hd : AutomorphicRepresentationsGL.IsDual (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) (AutomorphicRepresentationsGL.Ld.pull M.c σ'.rp) := by
    refine (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).gk M.pt n _ _ (LocalCorrespondence.LocalLanglandsTwistDual.good_p LocalCorrespondence.generic_induced_data_holds M σ) ⟨e.trans Q, fun g y => ?_⟩
    show σ.π P (e (σ'.π (AutomorphicRepresentationsGL.Ld.gm M.c g) y)) = σ.π (AutomorphicRepresentationsGL.Ld.gm M.c (SymplecticTransfer.starGL g)) (σ.π P (e y))
    rw [gm_star M g, star_eq, he, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    congr 2
    exact (inv_mul_cancel_right _ _).symm
  refine (LocalCorrespondence.generic_induced_data_holds.dual x n σ σ').2 ?_
  obtain ⟨B, hB, hinv⟩ := hd
  refine ⟨B, hB, fun g => ?_⟩
  have k := hinv (AutomorphicRepresentationsGL.Ld.gm M.c.symm g)
  have e1 : AutomorphicRepresentationsGL.Ld.gm M.c (AutomorphicRepresentationsGL.Ld.gm M.c.symm g) = g := Units.ext (Matrix.ext fun i j => M.c.apply_symm_apply _)
  intro a b
  have k2 := k a b
  change B (σ.π (AutomorphicRepresentationsGL.Ld.gm M.c (AutomorphicRepresentationsGL.Ld.gm M.c.symm g)) a) (σ'.π (AutomorphicRepresentationsGL.Ld.gm M.c (AutomorphicRepresentationsGL.Ld.gm M.c.symm g)) b) = B a b at k2
  rw [e1] at k2
  exact k2

end ArtinGaloisProofs.GelfandKazhdanDual₂

theorem ArtinGalois.Fam.gKDual_holds : ArtinGalois.Fam.GelfandKazhdanDuality := by
  unfold ArtinGalois.Fam.GelfandKazhdanDuality
  exact ArtinGaloisProofs.GelfandKazhdanDual₂.isDual_of_transposeInverse_twist
