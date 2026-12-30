import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfoldingPointwise.MatrixIdentity
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnfolding
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS

section pieces
variable {K : Type} [Field K] {n r : ℕ}

def MiddleUnitriangularBlock (bA : QL.TA n r → K) : Matrix (Fin (n - 2 * r)) (Fin (n - 2 * r)) K := Matrix.of fun l l' =>
  if l = l' then 1 else if h : l.val < l'.val then
    bA ⟨(⟨l.val, by omega⟩, ⟨l'.val, by omega⟩), Fin.mk_lt_mk.2 h, by simp only; omega⟩ else 0
def Ymb (h : 2 * r < n) (bB : QL.UpperTriangularTailIndex n r → K) : Matrix (Fin (n - 2 * r)) (Fin r) K := Matrix.of fun l c =>
  bB ⟨(⟨l.val, by omega⟩, ⟨n - 2 * r + c.val, by omega⟩), Fin.mk_lt_mk.2 (by omega), by simp only; omega⟩
def Ybr (h : 2 * r < n) (bB : QL.UpperTriangularTailIndex n r → K) : Matrix (Fin r) (Fin r) K := Matrix.of fun c c' =>
  if c = c' then 1 else if hc : c.val < c'.val then
    bB ⟨(⟨n - 2 * r + c.val, by omega⟩, ⟨n - 2 * r + c'.val, by omega⟩), Fin.mk_lt_mk.2 (by omega), by simp only; omega⟩
  else 0
def MiddleColumnEntries (h : 2 * r < n) (z : Fin r × Fin (n - r - 1) → K) : Matrix (Fin r) (Fin (n - 2 * r)) K := Matrix.of fun i l =>
  if hl : 1 ≤ l.val then z (i, ⟨l.val - 1, by omega⟩) else 0
def LastColumnsBlock (h : 2 * r < n) (z : Fin r × Fin (n - r - 1) → K) : Matrix (Fin r) (Fin r) K := Matrix.of fun i c =>
  z (i, ⟨n - 2 * r - 1 + c.val, by omega⟩)
def stackedColumnBlock {m : ℕ} (A : Matrix (Fin r) (Fin r) K) (B : Matrix (Fin m) (Fin r) K) : Matrix (Fin r ⊕ Fin m) (Fin r) K :=
  Matrix.of fun p c => Sum.elim (fun i => A i c) (fun l => B l c) p

def firstColumnMatrix₃ {m : ℕ} (z : Fin r → K) : Matrix (Fin r) (Fin m) K := Matrix.of fun i l => if l.val = 0 then z i else 0
def YMm (bM : QL.InertMiddleCoordinates n r → K) : Matrix (Fin (n - 2 * r)) (Fin (n - 2 * r)) K := Matrix.of fun l l' =>
  if l = l' then 1 else if hl : l.val < l'.val then
    bM ⟨(⟨r + l.val, by omega⟩, ⟨r + l'.val, by omega⟩), Fin.mk_lt_mk.2 (by omega), by simp only; omega, by simp only; omega⟩
  else 0
def TopMiddleBlock (h : 2 * r < n) (bF : QL.OffBlockIndex n r → K) : Matrix (Fin r) (Fin (n - 2 * r)) K := Matrix.of fun i l =>
  bF ⟨(⟨i.val, by omega⟩, ⟨r + l.val, by omega⟩), Fin.mk_lt_mk.2 (by (try simp only); omega), by (try simp only); omega,
    by (try simp only); omega, by (try simp only); omega⟩
def TopLastBlock (h : 2 * r < n) (bF : QL.OffBlockIndex n r → K) : Matrix (Fin r) (Fin r) K := Matrix.of fun i c =>
  bF ⟨(⟨i.val, by omega⟩, ⟨n - r + c.val, by omega⟩), Fin.mk_lt_mk.2 (by (try simp only); omega), by (try simp only); omega,
    by (try simp only); omega, by (try simp only); omega⟩
def MiddleLastBlock (h : 2 * r < n) (bF : QL.OffBlockIndex n r → K) : Matrix (Fin (n - 2 * r)) (Fin r) K := Matrix.of fun l c =>
  bF ⟨(⟨r + l.val, by omega⟩, ⟨n - r + c.val, by omega⟩), Fin.mk_lt_mk.2 (by (try simp only); omega), by (try simp only); omega,
    by (try simp only); omega, by (try simp only); omega⟩

end pieces

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

theorem splitUnipotentSection_eq_submatrix_fromBlocks {n r : ℕ} (h : 2 * r < n) (bA : QL.TA n r → Q.x.K) (bB : QL.UpperTriangularTailIndex n r → Q.x.K)
    (z : Fin r × Fin (n - r - 1) → Q.x.K) :
    Q.splitUnipotentSection n r bA bB z = (fromBlocks (fromBlocks 1 (MiddleColumnEntries h z) 0 (MiddleUnitriangularBlock bA)) (stackedColumnBlock (LastColumnsBlock h z) (Ymb h bB)) 0 (Ybr h bB)).submatrix
      (e3 n r h.le) (e3 n r h.le) := by
  ext i j
  simp only [submatrix_apply, QS.splitUnipotentSection, of_apply, e3, Equiv.coe_fn_mk]
  split_ifs <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.one_apply, Matrix.zero_apply, stackedColumnBlock, MiddleUnitriangularBlock, Ymb, Ybr, MiddleColumnEntries, LastColumnsBlock, of_apply, Sum.elim_inl, Sum.elim_inr] <;>
    (try split_ifs) <;>
    first | rfl | omega | (exfalso; omega) | (simp_all [Fin.ext_iff]; done) | (simp_all [Fin.ext_iff]; omega) |
      (congr 1; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega) |
      (congr 2; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega) |
      (congr 1; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega) |
      (congr 2; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega) | skip

theorem nUp_rep {n r : ℕ} (h : 2 * r < n) (z : Fin r → Q.x.K) :
    Q.nUp n r r z = (fromBlocks (fromBlocks 1 (firstColumnMatrix₃ z) 0 1) 0 0 1).submatrix (e3 n r h.le) (e3 n r h.le) := by
  ext i j
  simp only [submatrix_apply, QS.nUp, of_apply, e3, Equiv.coe_fn_mk]
  split_ifs <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.one_apply, Matrix.zero_apply, firstColumnMatrix₃, of_apply] <;>
    (try split_ifs) <;>
    first | rfl | omega | (exfalso; omega) | (simp_all [Fin.ext_iff]; done) | (simp_all [Fin.ext_iff]; omega) |
      (congr 1; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega) |
      (congr 2; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega) |
      (congr 1; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega) |
      (congr 2; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega) | skip

theorem splitLocalYElement_eq_submatrix_fromBlocks {n r : ℕ} (h : 2 * r < n) (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF : QL.OffBlockIndex n r → Q.x.K) :
    Q.splitLocalYElement n r bM bF = (fromBlocks (fromBlocks 1 (TopMiddleBlock h bF) 0 (YMm bM)) (stackedColumnBlock (TopLastBlock h bF) (MiddleLastBlock h bF)) 0 1).submatrix
      (e3 n r h.le) (e3 n r h.le) := by
  ext i j
  simp only [submatrix_apply, QS.splitLocalYElement, of_apply, e3, Equiv.coe_fn_mk]
  split_ifs <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.one_apply, Matrix.zero_apply, stackedColumnBlock, YMm, TopMiddleBlock, TopLastBlock, MiddleLastBlock, of_apply, Sum.elim_inl, Sum.elim_inr] <;>
    (try split_ifs) <;>
    first | rfl | omega | (exfalso; omega) | (simp_all [Fin.ext_iff]; done) | (simp_all [Fin.ext_iff]; omega) |
      (congr 1; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega) |
      (congr 2; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega) |
      (congr 1; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega) |
      (congr 2; apply Prod.ext <;> apply Fin.ext <;> simp <;> omega) | skip

end ArtinGaloisProofs.SplitUnfolding
