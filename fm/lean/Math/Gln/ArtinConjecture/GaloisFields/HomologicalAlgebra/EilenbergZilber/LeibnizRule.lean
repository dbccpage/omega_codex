import Gln.ArtinConjecture.GaloisFields.Statements.CocycleOperator.Eigenvalue
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.EilenbergZilber.ShuffleBoundary
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.EilenbergZilberLists
open ArtinSoluble.Z.K (cob)
open ArtinSoluble.L.Op (ez)

variable {I I' A : Type} [AddCommGroup A]

theorem ez_eq_shuffle : ∀ (s : List I) (t : List I') (c : List (I × I') → A),
    ez c s t = ArtinGaloisProofs.EilenbergZilberSlant.sh s t c := by
  intro s
  induction s with
  | nil => intro t c; rw [ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_left]; simp [ez]
  | cons x xs ihx =>
    intro t
    induction t with
    | nil => intro c; rw [ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_right]; simp [ez]
    | cons y ys ihy =>
      intro c
      rw [ArtinGaloisProofs.EilenbergZilberSlant.sh_cons, ez, ihx, ihy]
      simp [List.isEmpty_iff]

theorem cob_erase : ∀ (s : List I) (f : List I → A),
    cob f s = ∑ j ∈ Finset.range s.length, ((-1 : ℤ) ^ j) • f (s.eraseIdx j) := by
  intro s
  induction s with
  | nil => intro f; simp [ArtinGaloisProofs.EilenbergZilberSlant.cob_nil]
  | cons x xs ih =>
    intro f
    rw [ArtinGaloisProofs.EilenbergZilberSlant.cob_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, pow_succ, mul_neg, mul_one, neg_smul,
      Finset.sum_neg_distrib, pow_zero, one_smul]
    abel

end ArtinGaloisProofs.EilenbergZilberLists

namespace ArtinGalois.HeckeEigenStandardLevel

theorem eilenbergZilberShuffleLeibniz_holds : ArtinGalois.HeckeEigenStandardLevel.EilenbergZilberShuffleLeibniz := by
  unfold ArtinGalois.HeckeEigenStandardLevel.EilenbergZilberShuffleLeibniz
  refine ⟨fun _ _ => 1, fun a _ => (-1) ^ (a + 1), ?_⟩
  intro I I' A _ β hβ s t _ _
  rw [ArtinGaloisProofs.EilenbergZilberLists.ez_eq_shuffle, ArtinGaloisProofs.EilenbergZilberSlant.sh_cob, hβ, ArtinGaloisProofs.EilenbergZilberLists.cob_erase, ArtinGaloisProofs.EilenbergZilberLists.cob_erase]
  simp [ArtinGaloisProofs.EilenbergZilberLists.ez_eq_shuffle]

end ArtinGalois.HeckeEigenStandardLevel
