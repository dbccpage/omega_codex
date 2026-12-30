import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.ChainSolutionRepresentation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.BlockLowerTriangular
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing
open scoped Classical Matrix

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ}

theorem c3_rep_tri {B : Type} [CommRing B] {P : Pl D Empty n B} {Λ : Type} [CommRing Λ] [Algebra Λ B] {S : D.K.Lev}
    (s : IsPlainSolution 0 D.F Λ S P) (j : Fin n) (hj : P.t j = 0) : IsBlockUpperTriangularRep (c := j.1) (c3_rep s) := by
  intro g i k hk hi
  rw [c3_rep_apply, c3_mat_eq s, toMat_apply]
  have hw : wt P.t i k = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_pos ⟨hk, hi⟩, hj])
  rw [hw, zero_mul]

theorem dual_blockLowerTriangular {G B : Type} [Group G] [CommRing B] {c : ℕ} {ρ : MatRep G (Fin (n + 1)) B} (h : IsBlockUpperTriangularRep (c := c) ρ) :
    c3TriL (c := c) (c3_dual ρ) := by
  intro g i k hi hk
  rw [c3_dual_apply, Matrix.transpose_apply]
  exact h g⁻¹ k i hi hk
end ArtinAllFieldsProofs.KuranishiAtP
