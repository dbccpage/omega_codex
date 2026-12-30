import Gln.ArtinConjecture.GaloisFields.Statements.SlopesAndWeights.SlopesAndUnitCriterion
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.B3break

theorem det_iter {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {n : ℕ}
    (g : S →ₐ[R] S) (k : ℕ) (M : Matrix (Fin n) (Fin n) S) :
    IsUnit M → IsUnit (M.map (⇑g)^[k]) := by
  intro hM
  rw [← AlgHom.coe_pow]
  exact hM.map ((g ^ k : S →ₐ[R] S) : S →+* S).mapMatrix

theorem wd_det {p n : ℕ} [Fact p.Prime] {H : Subgroup (PadicHodge.Γ p)} {U : PadicHodge.LRep p n} {r N}
    (h : PadicHodge.IsWeilDeligneRepOf H U r N) {γ : PadicHodge.Γ p} (hγ : γ ∈ H) {a b : ℕ} (hd : PadicHodge.Deg γ a b) : (r γ).det ≠ 0 := by
  obtain ⟨-, H', W, -, -, -, -, h5⟩ := h
  have e := h5 γ hγ a b hd
  have := (PadicHodge.V.nontrivial_tens (p := p)).2.1
  intro h0
  have hL : IsUnit ((PadicHodge.act PadicHodge.σS U γ W.val).map (⇑(PadicHodge.algClosureTensorMap PadicHodge.φS))^[b]) := by
    refine det_iter _ b _ ?_
    unfold PadicHodge.act
    refine IsUnit.mul ?_ ?_
    · exact (U γ).isUnit.map (algebraMap (PadicHodge.Qp p) (PadicHodge.Qp p ⊗[ℤ_[p]] PadicHodge.Bst p)).mapMatrix
    · exact W.isUnit.map (PadicHodge.algClosureTensorMap (PadicHodge.σS γ)).toRingHom.mapMatrix
  rw [e, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hL
  have hX : ((r γ).map (algebraMap (PadicHodge.Qp p) (PadicHodge.Qp p ⊗[ℤ_[p]] PadicHodge.Bst p))).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  rw [hX, mul_zero] at hL
  exact not_isUnit_zero hL

end ArtinGaloisProofs.B3break
