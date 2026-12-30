import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockMatrices.Basic

open Matrix RamanujanSelberg
open scoped Kronecker

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BlockDiagonalMatrices₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {R : Type} [CommRing R] {i l : ℕ}

@[simp] theorem castAdd_ne_natAdd₂ (p : Fin i) (q : Fin l) : Fin.castAdd l p ≠ Fin.natAdd i q := by
  intro h; have := congrArg Fin.val h; simp at this; omega

@[simp] theorem natAdd_ne_castAdd₃ (p : Fin i) (q : Fin l) : Fin.natAdd i q ≠ Fin.castAdd l p := fun h => castAdd_ne_natAdd₂ p q h.symm

theorem glmap_val {R' : Type} [CommRing R'] (f : R →+* R') {n : ℕ} (g : GL (Fin n) R) :
    (GeneralLinearGroup.map f g).val = g.val.map f := rfl

theorem glmap_inv {R' : Type} [CommRing R'] (f : R →+* R') {n : ℕ} (g : GL (Fin n) R) :
    (GeneralLinearGroup.map f g).inv = g.inv.map f := rfl

theorem emb_val {R' : Type} [CommRing R'] (f : R →ₙ+* R') {n : ℕ} (g : GL (Fin n) R) :
    (emb f g).val = 1 + (g.val - 1).map f := rfl

theorem emb_inv {R' : Type} [CommRing R'] (f : R →ₙ+* R') {n : ℕ} (g : GL (Fin n) R) :
    (emb f g).inv = 1 + (g.inv - 1).map f := rfl

theorem f_map_gl {R' : Type} [CommRing R'] (f : R →+* R') (a : GL (Fin i) R) (d : GL (Fin l) R) :
    GeneralLinearGroup.map f (bl a d) = bl (GeneralLinearGroup.map f a) (GeneralLinearGroup.map f d) := by
  apply Units.ext
  rw [glmap_val, blockDiag_val, blockDiag_val, glmap_val, glmap_val, rb, rb, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map]
  simp

theorem embedding_blockDiag {R' : Type} [CommRing R'] (f : R →ₙ+* R') (a : GL (Fin i) R) (d : GL (Fin l) R) :
    emb f (bl a d) = bl (emb f a) (emb f d) := by
  apply Units.ext
  rw [emb_val, blockDiag_val, blockDiag_val, emb_val, emb_val]
  ext p q
  refine Fin.addCases (fun p => ?_) (fun p => ?_) p <;> refine Fin.addCases (fun q => ?_) (fun q => ?_) q <;>
    simp [rb, one_apply]

theorem emb_tinv_eq_tinv_emb {R' : Type} [CommRing R'] (f : R →ₙ+* R') {n : ℕ} (a : GL (Fin n) R) :
    emb f (transposeInverse₃ a) = transposeInverse₃ (emb f a) := by
  apply Units.ext
  show 1 + (a.invᵀ - 1).map f = (emb f a).invᵀ
  rw [emb_inv, transpose_add, transpose_one, ← transpose_map, transpose_sub, transpose_one]

theorem f_emb_uni {R' : Type} [CommRing R'] (f : R →ₙ+* R') (x : Blk (i + l) i → R) :
    emb f (uni x) = uni (f ∘ x) := by
  apply Units.ext
  rw [emb_val]
  show 1 + ((1 + blk x) - 1).map f = 1 + blk (f ∘ x)
  rw [add_sub_cancel_left]; congr 1
  ext a b; simp only [blk, map_apply, of_apply, Function.comp_apply]; split_ifs <;> simp

theorem diagonalUnit_eq_blockDiag (t : Fin (i + l) → Rˣ) :
    dg t = bl (dg fun a => t (Fin.castAdd l a)) (dg fun a => t (Fin.natAdd i a)) := by
  apply Units.ext
  show diagonal (fun k => (t k : R)) = rb (fromBlocks (diagonal fun a => (t (Fin.castAdd l a) : R)) 0 0
    (diagonal fun a => (t (Fin.natAdd i a) : R)))
  rw [fromBlocks_diagonal, rb, reindex_apply, submatrix_diagonal_equiv]
  congr 1; funext k; refine Fin.addCases (fun p => ?_) (fun p => ?_) k <;> simp

theorem dia_eq_bl_dia_one (z : Rˣ) : (blockScalarDiagonal i z : GL (Fin (i + l)) R) = bl (blockScalarDiagonal i z) 1 := by
  apply Units.ext
  show diagonal (fun a : Fin (i + l) => if a.val < i then (z : R) else 1) =
    rb (fromBlocks (diagonal fun a : Fin i => if a.val < i then (z : R) else 1) 0 0 (1 : Matrix (Fin l) (Fin l) R))
  rw [← diagonal_one, fromBlocks_diagonal, rb, reindex_apply, submatrix_diagonal_equiv]
  congr 1; funext k; refine Fin.addCases (fun p => ?_) (fun p => ?_) k <;> simp

theorem f_ex (a : GL (Fin i) R) (d : GL (Fin l) R) (y : Fin i → Fin l → R) :
    ∃ x : Blk (i + l) i → R, (uni x * bl a d).val = bm a.val y d.val := by
  refine ⟨xb (of y * d.inv), ?_⟩
  show (uni _ * bl a d).val = rb (fromBlocks a.val (of y) 0 d.val)
  rw [Units.val_mul, uni_val, blockDiag_val, ← rb_map_mul, fromBlocks_multiply, Xb_xb_cancel]
  congr 1; simp [Matrix.mul_assoc]

def gam (a : GL (Fin i) R) (d : GL (Fin l) R) : GL (Blk (i + l) i) R :=
  ⟨reindex bE.symm bE.symm (a.val ⊗ₖ d.invᵀ), reindex bE.symm bE.symm (a.inv ⊗ₖ d.valᵀ), by
    simp only [reindex_apply, submatrix_mul_equiv]
    rw [← mul_kronecker_mul, ← transpose_mul, a.val_inv, d.val_inv, transpose_one, one_kronecker_one, submatrix_one_equiv], by
    simp only [reindex_apply, submatrix_mul_equiv]
    rw [← mul_kronecker_mul, ← transpose_mul, a.inv_val, d.inv_val, transpose_one, one_kronecker_one, submatrix_one_equiv]⟩

theorem Xb_kronecker_mulVec {S : Type} [CommRing S] (A : Matrix (Fin i) (Fin i) S) (B : Matrix (Fin l) (Fin l) S) (x : Blk (i + l) i → S) :
    UnipotentBlockMatrix₂ (reindex bE.symm bE.symm (A ⊗ₖ Bᵀ) *ᵥ x) = A * UnipotentBlockMatrix₂ x * B := by
  ext p q
  simp only [UnipotentBlockMatrix₂, mulVec, dotProduct, reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rw [← Equiv.sum_comp bE.symm]
  simp only [UnipotentBlockMatrix₂, Equiv.apply_symm_apply, Fintype.sum_prod_type, kroneckerMap_apply, transpose_apply, mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem f_conj {S : Type} [CommRing S] (a : GL (Fin i) S) (d : GL (Fin l) S) (x : Blk (i + l) i → S) :
    bl a d * uni x = uni (reindex bE.symm bE.symm (a.val ⊗ₖ d.invᵀ) *ᵥ x) * bl a d := by
  apply Units.ext
  simp only [Units.val_mul, uni_val, blockDiag_val, ← rb_map_mul, fromBlocks_multiply, Xb_kronecker_mulVec]
  congr 1; simp [Matrix.mul_assoc]

theorem gam_map {R' : Type} [CommRing R'] (f : R →+* R') (a : GL (Fin i) R) (d : GL (Fin l) R) :
    (gam a d).val.map f = reindex bE.symm bE.symm ((GeneralLinearGroup.map f a).val ⊗ₖ (GeneralLinearGroup.map f d).invᵀ) := by
  ext p q
  simp only [gam, Units.val_mk, glmap_val, glmap_inv, reindex_apply, submatrix_apply, map_apply, kroneckerMap_apply,
    transpose_apply, map_mul]

theorem f_gam (a : GL (Fin i) R) (d : GL (Fin l) R) : ∃ γ : GL (Blk (i + l) i) R, ∀ (R' : Type) [CommRing R']
    (f : R →+* R') x, GeneralLinearGroup.map f (bl a d) * uni x = uni (γ.val.map f *ᵥ x) * GeneralLinearGroup.map f (bl a d) :=
  ⟨gam a d, fun R' _ f x => by rw [gam_map, f_map_gl]; exact f_conj _ _ _⟩

end
end GeneralLinearForms.GodementJacquet.BlockDiagonalMatrices₂
