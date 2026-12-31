import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.WeylElements.Lemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorLongWeylElement
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ}

theorem sv {m : ℕ} (M : Matrix (Fin m) (Fin m) R) (a : Fin m) : Pi.single a 1 ᵥ* M = M a := by
  rw [single_one_vecMul]; rfl

theorem col_inv (h : GL (Fin n) R) (i : Fin n) : h.val *ᵥ (fun k => h.inv k i) = Pi.single i 1 := by
  funext a
  have := congrFun (congrFun h.val_inv a) i
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simp only [mulVec, dotProduct, Pi.single_apply]
  exact this

theorem single_vecMul_tinv_eq_inv_col (h : GL (Fin n) R) (i : Fin n) : Pi.single i 1 ᵥ* (transposeInverse₃ h).val = fun k => h.inv k i := by
  rw [sv]; rfl

theorem longProduct_mul_leviEmbedding_val (H : Rel R n) (Hr : St_row) (Hm : LeviEmbeddingProperties R n) (h : GL (Fin n) R) :
    pr (eM R + fM R) Finset.univ * (lv h).val = h.val.det • ((lv (transposeInverse₃ h)).val * pr (eM R + fM R) Finset.univ) := by
  refine (Hr R n (fun i => -((-1 : R) ^ (Finset.univ : Finset (Fin n)).card • lc (eM R) (fun k => h.inv k i)))).1
    _ _ ?_ ?_ ?_
  · have e1 : ∀ (z : R) (X : SpinorMatrix R n), (z • X) (oo n) = z • X (oo n) := fun _ _ => rfl
    rw [Matrix.mul_apply_eq_vecMul, pr_eM_add_fM_oo_eq_single H, sv, e1, Matrix.mul_apply_eq_vecMul, Hm.leviVacuumVector,
      sv, pr_eM_add_fM_oo_eq_single H, Hm.val]
    show pr (fun i => lc (fM R) (h.val i)) ((ix n).symm (ix n Finset.univ)) (oo n) = _
    rw [Equiv.symm_apply_apply, ((Hr R n (fM R)).2 H.ff).2.2 h.val, e1, H.vacuumVectorRelations.2.2]
  · intro i
    have h1 := (Hm.cj h (fun k => h.inv k i)).1
    rw [col_inv, lc_single] at h1
    rw [← mul_assoc, fW1 H, neg_mul, smul_mul_assoc, mul_assoc _ (eM R i), ← h1, mul_neg, mul_smul_comm, mul_assoc]
  · intro i
    have h1 := (Hm.cj (transposeInverse₃ h) (Pi.single i 1)).2.1
    rw [single_vecMul_tinv_eq_inv_col, lc_single] at h1
    rw [mul_smul_comm, ← mul_assoc, h1, mul_assoc, fW H, smul_mul_assoc, mul_neg, mul_neg, mul_smul_comm,
      mul_smul_comm, mul_assoc]

theorem longElement_mul_leviEmbedding (H : Rel R n) (Hr : St_row) (Hm : LeviEmbeddingProperties R n) (h : GL (Fin n) R) :
    ww R n * lv h = blockScalarDiagonal (2 ^ n) (GeneralLinearGroup.det h) * lv (transposeInverse₃ h) * ww R n := by
  apply Units.ext
  simp only [Units.val_mul, (Hm.mem false h _).2.2.1, w_val H, GeneralLinearGroup.val_det_apply]
  rw [longProduct_mul_leviEmbedding_val H Hr Hm, smul_mul_assoc, one_mul, smul_mul_assoc]

theorem det_spinScalar (Hm : LeviEmbeddingProperties R n) (z : Rˣ) : GeneralLinearGroup.det (blockScalarDiagonal (2 ^ n) z : SpinorGL R n) = z ^ 2 ^ n := by
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply, (Hm.mem false 1 z).2.2.1, det_smul, det_one, mul_one, Fintype.card_fin,
    Units.val_pow_eq_pow_val]

theorem det_leviEmbedding_sq (H : Rel R n) (Hr : St_row) (Hm : LeviEmbeddingProperties R n) (h : GL (Fin n) R) :
    GeneralLinearGroup.det (SpinorDefinitions.lv h) ^ 2 = GeneralLinearGroup.det h ^ 2 ^ n := by
  have h1 := congrArg GeneralLinearGroup.det (longElement_mul_leviEmbedding H Hr Hm h)
  rw [map_mul, map_mul, map_mul, det_spinScalar Hm, Hm.tr, det_transposeInv₂, mul_comm, mul_left_inj] at h1
  rw [sq]; nth_rewrite 1 [h1]; rw [inv_mul_cancel_right]

theorem main : St_rel → St_row → AllLeviEmbeddingProperties → AllWeylElementProperties := fun H Hr Hm R _ n =>
  { val := fun I => ⟨w_val (H R n) I, w_inv (H R n) I⟩
    cj := fun I i => by
      rw [w_val (H R n)]; exact ⟨weylProduct_mul_eM (H R n) I i, weylProduct_mul_fM (H R n) I i, pr_eM_add_fM_mul_pM (H R n) I⟩
    ent := fun I A B => by rw [w_val (H R n)]; exact weylProduct_entries I A B
    weylVacuumVector := fun I => by rw [w_val (H R n)]; exact pr_eM_add_fM_oo_eq_single (H R n) I
    mem := fun d I => w_mem (H R n) d I
    lv := longElement_mul_leviEmbedding (H R n) Hr (Hm R n)
    det := det_leviEmbedding_sq (H R n) Hr (Hm R n) }

end GeneralLinearForms.Proofs₂.SpinorLongWeylElement
