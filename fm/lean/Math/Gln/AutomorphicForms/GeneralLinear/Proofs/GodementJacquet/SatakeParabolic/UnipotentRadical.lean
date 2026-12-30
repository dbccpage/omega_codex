import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.SatakeParabolic.GroupTheoreticCore

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.SatakeParabolic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.HeckeDoubleCosetCommutation

section mat
variable {R : Type} [CommRing R] {i l : ℕ}

def bx (a : Matrix (Fin i) (Fin i) R) (d : Matrix (Fin l) (Fin l) R) : Matrix (Fin (i + l)) (Fin (i + l)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks a 0 0 d)

theorem blockDiag_castAdd_castAdd (a : Matrix (Fin i) (Fin i) R) (d : Matrix (Fin l) (Fin l) R) (s t : Fin i) : bx a d (Fin.castAdd l s) (Fin.castAdd l t) = a s t := by
  simp [bx]
theorem blockDiag_natAdd_castAdd (a : Matrix (Fin i) (Fin i) R) (d : Matrix (Fin l) (Fin l) R) (s : Fin l) (t : Fin i) : bx a d (Fin.natAdd i s) (Fin.castAdd l t) = 0 := by
  simp [bx]
theorem blockDiag_natAdd_natAdd (a : Matrix (Fin i) (Fin i) R) (d : Matrix (Fin l) (Fin l) R) (s t : Fin l) : bx a d (Fin.natAdd i s) (Fin.natAdd i t) = d s t := by
  simp [bx]

theorem blk_col (x : Blk (i + l) i → R) (c : Fin (i + l)) (t : Fin i) : blk x c (Fin.castAdd l t) = 0 := by
  simp [blk]
theorem blk_row (x : Blk (i + l) i → R) (s : Fin l) (c : Fin (i + l)) : blk x (Fin.natAdd i s) c = 0 := by
  simp [blk]

theorem e1 (x : Blk (i + l) i → R) (a : Matrix (Fin i) (Fin i) R) (d : Matrix (Fin l) (Fin l) R) (s t : Fin i) :
    ((1 + blk x) * bx a d) (Fin.castAdd l s) (Fin.castAdd l t) = a s t := by
  rw [add_mul, one_mul, Matrix.add_apply, blockDiag_castAdd_castAdd, mul_apply, Fin.sum_univ_add]
  simp [blk_col, blockDiag_natAdd_castAdd]
theorem e2 (x : Blk (i + l) i → R) (a : Matrix (Fin i) (Fin i) R) (d : Matrix (Fin l) (Fin l) R) (s t : Fin l) :
    ((1 + blk x) * bx a d) (Fin.natAdd i s) (Fin.natAdd i t) = d s t := by
  rw [add_mul, one_mul, Matrix.add_apply, blockDiag_natAdd_natAdd, mul_apply]
  simp [blk_row]
theorem e3 (x : Blk (i + l) i → R) (a : Matrix (Fin i) (Fin i) R) (d : Matrix (Fin l) (Fin l) R) (s t : Fin i) :
    (bx a d * (1 - blk x)) (Fin.castAdd l s) (Fin.castAdd l t) = a s t := by
  rw [mul_sub, mul_one, Matrix.sub_apply, blockDiag_castAdd_castAdd, mul_apply]
  simp [blk_col]
theorem e4 (x : Blk (i + l) i → R) (a : Matrix (Fin i) (Fin i) R) (d : Matrix (Fin l) (Fin l) R) (s t : Fin l) :
    (bx a d * (1 - blk x)) (Fin.natAdd i s) (Fin.natAdd i t) = d s t := by
  rw [mul_sub, mul_one, Matrix.sub_apply, blockDiag_natAdd_natAdd, mul_apply, Fin.sum_univ_add]
  simp [blk_row, blockDiag_natAdd_castAdd]

theorem uni_zero (B : BlockMatrixIdentities R i l) : RamanujanSelberg.uni (0 : Blk (i + l) i → R) = 1 := by
  have := B.add 0 0
  rw [add_zero] at this
  exact (mul_eq_left.1 this.symm)

def NN (B : BlockMatrixIdentities R i l) : Subgroup (GL (Fin (i + l)) R) where
  carrier := {g | ∃ x : Blk (i + l) i → R, g = RamanujanSelberg.uni x}
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, (B.add x y).symm⟩
  one_mem' := ⟨0, (uni_zero B).symm⟩
  inv_mem' := by
    rintro _ ⟨x, rfl⟩
    refine ⟨-x, ?_⟩
    apply inv_eq_of_mul_eq_one_right
    rw [← B.add, add_neg_cancel, uni_zero B]

theorem levi_conj_mem_unipotentRadical (B : BlockMatrixIdentities R i l) (a : GL (Fin i) R) (d : GL (Fin l) R) (n : GL (Fin (i + l)) R) (hn : n ∈ NN B) :
    bl a d * n * (bl a d)⁻¹ ∈ NN B := by
  obtain ⟨x, rfl⟩ := hn
  obtain ⟨γ, hγ⟩ := (B.val a d).2.2.2
  have h := hγ R (RingHom.id R) x
  simp only [GeneralLinearGroup.map_id, MonoidHom.id_apply] at h
  exact ⟨_, by rw [h, mul_inv_cancel_right]⟩

end mat

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i l : ℕ}

theorem bl_mem_KO_of_mem_KO (hbl : AllBlockMatrixIdentities) {a : GL (Fin i) (v.adicCompletion k)} (ha : a ∈ KO v i) {d : GL (Fin l) (v.adicCompletion k)} (hd : d ∈ KO v l) :
    bl a d ∈ KO v (i + l) := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨d', rfl⟩ := hd
  exact ⟨bl a' d', ((hbl _ i l).map _ a' d').1 _⟩

theorem wd (hb : ConverseTheoremPreliminaries.St_base) (x : Blk (i + l) i → v.adicCompletion k) (a : GL (Fin i) (v.adicCompletion k))
    (d : GL (Fin l) (v.adicCompletion k)) (h : RamanujanSelberg.uni x * bl a d ∈ KO v (i + l)) : a ∈ KO v i ∧ d ∈ KO v l := by
  have h' := ((hb.cmp k (i + l)).ko v _).1 h
  have hv : (RamanujanSelberg.uni x * bl a d).val = (1 + blk x) * bx a.val d.val := rfl
  have hi : (RamanujanSelberg.uni x * bl a d).inv = bx a.inv d.inv * (1 - blk x) := rfl
  constructor
  · refine ((hb.cmp k i).ko v _).2 fun s t => ?_
    have := h' (Fin.castAdd l s) (Fin.castAdd l t)
    rwa [hv, hi, e1, e3] at this
  · refine ((hb.cmp k l).ko v _).2 fun s t => ?_
    have := h' (Fin.natAdd i s) (Fin.natAdd i t)
    rwa [hv, hi, e2, e4] at this

theorem par (hb : ConverseTheoremPreliminaries.St_base) (hbl : AllBlockMatrixIdentities) : Par (KO v (i + l)) (NN (hbl (v.adicCompletion k) i l)) (KO v i) (KO v l) bl where
  mul := fun a a' d d' => (hbl _ i l).mul.2 a a' d d'
  one := (hbl _ i l).mul.1
  k := fun a ha d hd => bl_mem_KO_of_mem_KO hbl ha hd
  nor := fun a d n hn => levi_conj_mem_unipotentRadical _ a d n hn
  wd := by
    rintro _ ⟨x, rfl⟩ a d h
    exact wd hb x a d h

end GeneralLinearForms.GodementJacquet.SatakeParabolic
