import Gln.ArtinConjecture.GaloisFields.Statements.SlopesAndWeights.AdditivityInExtensions
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilDeligneStructure
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilGroupDegrees
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.W Polynomial Matrix

noncomputable section
namespace ArtinGaloisProofs.SlopesInExtensions

section blocks
variable {R : Type} [CommRing R] {k n : ℕ}
def bd (A : Matrix (Fin k) (Fin k) R) (B : Matrix (Fin k) (Fin n) R) (C : Matrix (Fin n) (Fin k) R)
    (D : Matrix (Fin n) (Fin n) R) : Matrix (Fin (k + n)) (Fin (k + n)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D)

theorem bd_mul (A : Matrix (Fin k) (Fin k) R) (B : Matrix (Fin k) (Fin n) R) (C : Matrix (Fin n) (Fin k) R)
    (D : Matrix (Fin n) (Fin n) R) (A' : Matrix (Fin k) (Fin k) R) (B' : Matrix (Fin k) (Fin n) R)
    (C' : Matrix (Fin n) (Fin k) R) (D' : Matrix (Fin n) (Fin n) R) :
    bd A B C D * bd A' B' C' D' =
      bd (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D') := by
  simp only [bd, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

theorem bd_map {S : Type} [CommRing S] (f : R → S) (A : Matrix (Fin k) (Fin k) R) (B : Matrix (Fin k) (Fin n) R)
    (C : Matrix (Fin n) (Fin k) R) (D : Matrix (Fin n) (Fin n) R) :
    (bd A B C D).map f = bd (A.map f) (B.map f) (C.map f) (D.map f) := by
  simp only [bd, Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.fromBlocks_map]

theorem bd_inj {A A' : Matrix (Fin k) (Fin k) R} {B B' : Matrix (Fin k) (Fin n) R} {C C' : Matrix (Fin n) (Fin k) R}
    {D D' : Matrix (Fin n) (Fin n) R} (h : bd A B C D = bd A' B' C' D') : A = A' ∧ B = B' ∧ C = C' ∧ D = D' :=
  Matrix.fromBlocks_inj.1 ((Matrix.reindex finSumFinEquiv finSumFinEquiv).injective h)

theorem bd_eta (M : Matrix (Fin (k + n)) (Fin (k + n)) R) : ∃ (A : Matrix (Fin k) (Fin k) R)
    (B : Matrix (Fin k) (Fin n) R) (C : Matrix (Fin n) (Fin k) R) (D : Matrix (Fin n) (Fin n) R), M = bd A B C D := by
  let M' := Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm M
  refine ⟨M'.toBlocks₁₁, M'.toBlocks₁₂, M'.toBlocks₂₁, M'.toBlocks₂₂, ?_⟩
  rw [bd, Matrix.fromBlocks_toBlocks]
  ext i j; simp [M']

@[simp] theorem bd_one : bd (1 : Matrix (Fin k) (Fin k) R) 0 0 (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [bd, Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem charpoly_bd (A : Matrix (Fin k) (Fin k) R) (B : Matrix (Fin k) (Fin n) R) (D : Matrix (Fin n) (Fin n) R) :
    (bd A B 0 D).charpoly = A.charpoly * D.charpoly := by
  rw [bd, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁]
end blocks

end ArtinGaloisProofs.SlopesInExtensions
