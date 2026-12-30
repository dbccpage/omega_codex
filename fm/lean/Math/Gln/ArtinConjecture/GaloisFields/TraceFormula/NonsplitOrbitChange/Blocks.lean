import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitChange.BlockMatrix
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.ThetaBlockAlgebra
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

section blocks2
variable {K : Type} [CommRing K] {n r : ℕ} (h : r ≤ n)

def b11 (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin r) (Fin r) K :=
  of fun i c => M ⟨i.val, by have := i.isLt; omega⟩ ⟨c.val, by have := c.isLt; omega⟩
def b12 (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin r) (Fin (n - r)) K :=
  of fun i c => M ⟨i.val, by have := i.isLt; omega⟩ ⟨c.val + r, by have := c.isLt; omega⟩
def b21 (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n - r)) (Fin r) K :=
  of fun i c => M ⟨i.val + r, by have := i.isLt; omega⟩ ⟨c.val, by have := c.isLt; omega⟩
def b22 (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n - r)) (Fin (n - r)) K :=
  of fun i c => M ⟨i.val + r, by have := i.isLt; omega⟩ ⟨c.val + r, by have := c.isLt; omega⟩

theorem bl_blocks_eq_self (M : Matrix (Fin n) (Fin n) K) : bl h (b11 h M) (b12 h M) (b21 h M) (b22 h M) = M := by
  ext i c
  rcases lt_or_ge i.val r with hi | hi <;> rcases lt_or_ge c.val r with hc | hc
  · rw [bl_apply_upper_left h _ _ _ _ i c hi hc]; rfl
  · rw [bl_apply_upper_right h _ _ _ _ i c hi hc]; simp only [b12, of_apply]; congr 1; ext; simp only; omega
  · rw [bl_apply_lower_left h _ _ _ _ i c hi hc]; simp only [b21, of_apply]; congr 1; ext; simp only; omega
  · rw [bl_apply_lower_right h _ _ _ _ i c hi hc]; simp only [b22, of_apply]; congr 1 <;> ext <;> simp only <;> omega

theorem eq_blockMatrix_of_blocks (M : Matrix (Fin n) (Fin n) K) {A : Matrix (Fin r) (Fin r) K} {B : Matrix (Fin r) (Fin (n - r)) K}
    {C : Matrix (Fin (n - r)) (Fin r) K} {D : Matrix (Fin (n - r)) (Fin (n - r)) K}
    (h1 : b11 h M = A) (h2 : b12 h M = B) (h3 : b21 h M = C) (h4 : b22 h M = D) : M = bl h A B C D := by
  rw [← bl_blocks_eq_self h M, h1, h2, h3, h4]

end blocks2

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r : ℕ} (h : r ≤ n)

theorem upperLeftBlock_rowUnipotent (j : ℕ) (hrj : r < j) (x : Fin r → Q.x.K) : b11 h (Q.nRow n r j x) = 1 := by
  ext a b; simp only [b11, QL.nRow, of_apply, Matrix.one_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega
theorem upperRightBlock_rowUnipotent (j : ℕ) (x : Fin r → Q.x.K) : b12 h (Q.nRow n r j x) = 0 := by
  ext a b; simp only [b12, QL.nRow, of_apply, Matrix.zero_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega
theorem lowerRightBlock_rowUnipotent (j : ℕ) (x : Fin r → Q.x.K) : b22 h (Q.nRow n r j x) = 1 := by
  ext a b; simp only [b22, QL.nRow, of_apply, Matrix.one_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega
theorem lowerLeftBlock_rowUnipotent_apply (j : ℕ) (x : Fin r → Q.x.K) (a : Fin (n - r)) (c : Fin r) :
    b21 h (Q.nRow n r j x) a c = if a.val + r + 1 = j then x c else 0 := by
  simp only [b21, QL.nRow, of_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega

theorem upperLeftBlock_columnUnipotent (j : ℕ) (hrj : r < j) (z : Fin r → Q.x.K) : b11 h (Q.nCol n r j z) = 1 := by
  ext a b; simp only [b11, QL.nCol, of_apply, Matrix.one_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega
theorem lowerLeftBlock_columnUnipotent (j : ℕ) (z : Fin r → Q.x.K) : b21 h (Q.nCol n r j z) = 0 := by
  ext a b; simp only [b21, QL.nCol, of_apply, Matrix.zero_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega
theorem lowerRightBlock_columnUnipotent (j : ℕ) (z : Fin r → Q.x.K) : b22 h (Q.nCol n r j z) = 1 := by
  ext a b; simp only [b22, QL.nCol, of_apply, Matrix.one_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega
theorem upperRightBlock_columnUnipotent_apply (j : ℕ) (z : Fin r → Q.x.K) (i : Fin r) (b : Fin (n - r)) :
    b12 h (Q.nCol n r j z) i b = if b.val + r = j then z i else 0 := by
  simp only [b12, QL.nCol, of_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega

end ArtinGaloisProofs.ThetaBlockAlgebra
