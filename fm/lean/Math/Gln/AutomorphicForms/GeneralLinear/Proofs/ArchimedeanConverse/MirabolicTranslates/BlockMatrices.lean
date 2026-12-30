import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.Gluing
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.IwahoriSubgroup.BlockMatrices
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.MirabolicDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.BlockEntries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicBlockMatrices
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.IwahoriBlockMatrices (mk mk_mul mk_one ext2 col_val eta mk_cc mk_cl mk_lc blockMatrix_last_last)

variable {R : Type} [CommRing R] {m : ℕ}

theorem up_val (g : GL (Fin m) R) : (up m.le_succ g).val = mk g.val 0 0 1 := by
  have h0 : ∀ k : Fin m, m ≠ k.val := fun k => k.2.ne'
  refine ext2 (fun i j => ?_) (fun i => ?_) (fun j => ?_) ?_
  · simp [up, inc, Matrix.mul_apply, Matrix.one_apply, Matrix.sub_apply, Fin.val_inj]
  · have h2 : i.val ≠ m := i.2.ne
    simp [up, inc, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, h0, h2]
  · simp [up, inc, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, h0]
  · simp [up, inc, Matrix.mul_apply, Matrix.one_apply, h0]

theorem mk_tr (A : Matrix (Fin m) (Fin m) R) (c r : Fin m → R) (u : R) : (mk A c r u)ᵀ = mk Aᵀ r c u :=
  ext2 (fun a b => by simp [Matrix.transpose_apply]) (fun a => by simp [Matrix.transpose_apply]) (fun b => by simp [Matrix.transpose_apply]) (by simp [Matrix.transpose_apply])

theorem row_val (x : Fin m → R) : (row x).val = mk 1 0 x 1 := by
  have : (row x).val = (RankinSelbergDefinitions.col m x : GL (Fin (m + 1)) R).valᵀ := by
    show ((RankinSelbergDefinitions.col m (-x) : GL (Fin (m + 1)) R)⁻¹).valᵀ = _
    rw [GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance.col_inv, neg_neg]
  rw [this, col_val, mk_tr, Matrix.transpose_one]

theorem lastRow_eq₂ (g : GL (Fin (m + 1)) R) : lastRow₄ g = g.val (Fin.last m) := GeneralLinearForms.Proofs₂.ArchimedeanIwasawaBlocks.lastRow_eq_val_last₂ g

theorem main : St_blk := by
  intro R _ m h r b
  refine ⟨?_, ?_, ?_, GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance.col_inv b, ?_, ?_, ?_⟩
  · apply Units.ext
    rw [Units.val_mul, Units.val_mul, up_val, row_val, row_val, mk_mul, mk_mul]
    congr 1 <;> simp
  · apply Units.ext
    rw [Units.val_mul, Units.val_mul, up_val, col_val, col_val, mk_mul, mk_mul]
    congr 1 <;> simp
  · rw [inv_eq_iff_mul_eq_one]
    apply Units.ext
    rw [Units.val_mul, row_val, row_val, mk_mul, Units.val_one, mk_one]
    congr 1 <;> simp
  · intro a c ha hc
    have ha' : a = Fin.last m := Fin.ext (by have := a.2; simp only [Fin.val_last]; omega)
    subst ha'
    rw [col_val]
    refine Fin.lastCases ?_ (fun c' => ?_) c
    · simp
    · have : Fin.last m ≠ c'.castSucc := (Fin.castSucc_lt_last c').ne'
      simp [this]
  · intro x
    rw [lastRow_eq₂, lastRow_eq₂, Units.val_mul, col_val]
    conv_lhs => rw [eta x.val, mk_mul]
    funext j
    refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp
  · intro x y
    rw [lastRow_eq₂, lastRow_eq₂, Units.val_mul]
    funext j
    simp [Matrix.mul_apply, vecMul, dotProduct]

end GeneralLinearForms.Proofs₂.MirabolicBlockMatrices
