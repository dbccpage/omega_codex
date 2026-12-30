import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.Blocks
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IwasawaDecomposition.TotallyRealField

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums

section
variable {R R' : Type} [CommRing R] [CommRing R'] {i l n j : ℕ} (f : R →+* R')
theorem map_uni (u : Blk n j → R) : GeneralLinearGroup.map f (uni u : GL (Fin n) R) = uni (f ∘ u) := by
  apply Units.ext; ext a b
  show f ((1 + blk u : Matrix _ _ R) a b) = (1 + blk (f ∘ u) : Matrix _ _ R') a b
  simp only [Matrix.add_apply, Matrix.one_apply, blk, of_apply]
  split_ifs <;> simp
theorem map_blockDiag₂ (a : GL (Fin i) R) (d : GL (Fin l) R) : GeneralLinearGroup.map f (bl a d) = bl (GeneralLinearGroup.map f a) (GeneralLinearGroup.map f d) := by
  apply Units.ext; ext r s
  show f ((bl a d).val r s) = (bl (GeneralLinearGroup.map f a) (GeneralLinearGroup.map f d)).val r s
  simp only [bl, reindex_apply, submatrix_apply]
  rcases finSumFinEquiv.symm r with r' | r' <;> rcases finSumFinEquiv.symm s with s' | s' <;> simp
theorem map_blockWeyl : GeneralLinearGroup.map f (wb i l : GL (Fin (i + l)) R) = wb i l := by
  apply Units.ext; ext a b
  show f ((1 : Matrix _ _ R).submatrix _ _ a b) = (1 : Matrix _ _ R').submatrix _ _ a b
  simp only [submatrix_apply, Matrix.one_apply]
  split_ifs <;> simp
theorem unipotentBlock_zero : (uni (0 : Blk n j → R) : GL (Fin n) R) = 1 := by
  apply Units.ext; ext a b
  show (1 + blk (0 : Blk n j → R) : Matrix _ _ R) a b = _
  simp [blk]
theorem parabolic_val_eq_fromBlocks (u : Blk (i + l) i → R) (a : GL (Fin i) R) (d : GL (Fin l) R) :
    (uni u * bl a d : GL (Fin (i + l)) R).val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.val (um u * d.val) 0 d.val) := by
  rw [Units.val_mul, unipotent_val_eq_reindex_fromBlocks]
  show reindex finSumFinEquiv finSumFinEquiv _ * reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.val 0 0 d.val) = _
  simp only [reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp
theorem par_blocks (u u' : Blk (i + l) i → R) (a a' : GL (Fin i) R) (d d' : GL (Fin l) R) (N : GL (Fin (i + l)) R) (h : uni u' * bl a' d' = uni u * bl a d * N) :
    (∀ r s, (a⁻¹ * a').val r s = N.val (Fin.castAdd l r) (Fin.castAdd l s)) ∧ ∀ r s, (d⁻¹ * d').val r s = N.val (Fin.natAdd i r) (Fin.natAdd i s) := by
  have h0 := congrArg Units.val h
  set B := reindex finSumFinEquiv.symm finSumFinEquiv.symm N.val with hB
  have hN : N.val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂) := by
    rw [fromBlocks_toBlocks, hB]; ext r s; simp
  rw [Units.val_mul _ N, parabolic_val_eq_fromBlocks, parabolic_val_eq_fromBlocks, hN] at h0
  simp only [reindex_apply, submatrix_mul_equiv, fromBlocks_multiply] at h0
  obtain ⟨h1, _, h3, h4⟩ := fromBlocks_inj.1 ((reindex finSumFinEquiv finSumFinEquiv).injective h0)
  have e21 : B.toBlocks₂₁ = 0 := by
    have := congrArg (fun M => d.inv * M) h3
    simpa [← Matrix.mul_assoc, d.inv_val] using this.symm
  have e22 : (d⁻¹ * d').val = B.toBlocks₂₂ := by
    have := congrArg (fun M => d.inv * M) h4
    simpa [← Matrix.mul_assoc, d.inv_val] using this
  have e11 : (a⁻¹ * a').val = B.toBlocks₁₁ := by
    rw [e21] at h1
    have := congrArg (fun M => a.inv * M) h1
    simpa [← Matrix.mul_assoc, a.inv_val] using this
  refine ⟨fun r s => ?_, fun r s => ?_⟩
  · rw [e11, hB]; simp [toBlocks₁₁]
  · rw [e22, hB]; simp [toBlocks₂₂]
end

variable {k : Type} [Field k] [NumberField k] {i l n : ℕ}

theorem wb_mem_KO (hc : St_cmp) (v : Pl k) : (wb i l : GL (Fin (i + l)) (v.adicCompletion k)) ∈ KO v (i + l) := by
  rw [(hc k (i + l)).ko]
  intro a b
  constructor
  · show ‖(1 : Matrix _ _ (v.adicCompletion k)).submatrix _ _ a b‖ ≤ 1
    simp only [submatrix_apply, Matrix.one_apply]; split_ifs <;> simp
  · show ‖(1 : Matrix _ _ (v.adicCompletion k)).submatrix _ _ a b‖ ≤ 1
    simp only [submatrix_apply, Matrix.one_apply]; split_ifs <;> simp
theorem blocks_eq_mod_maximalCompact (hc : St_cmp) (v : Pl k) (u u' : Blk (i + l) i → v.adicCompletion k) (a a' : GL (Fin i) (v.adicCompletion k)) (d d' : GL (Fin l) (v.adicCompletion k))
    (κ κ' : GL (Fin (i + l)) (v.adicCompletion k)) (hκ : κ ∈ KO v (i + l)) (hκ' : κ' ∈ KO v (i + l)) (h : uni u * bl a d * wb i l * κ = uni u' * bl a' d' * wb i l * κ') :
    a⁻¹ * a' ∈ KO v i ∧ d⁻¹ * d' ∈ KO v l := by
  have hN : wb i l * κ * κ'⁻¹ * (wb i l)⁻¹ ∈ KO v (i + l) := mul_mem (mul_mem (mul_mem (wb_mem_KO hc v) hκ) (inv_mem hκ')) (inv_mem (wb_mem_KO hc v))
  have e1 : uni u' * bl a' d' = uni u * bl a d * (wb i l * κ * κ'⁻¹ * (wb i l)⁻¹) := by
    have : uni u' * bl a' d' = uni u * bl a d * wb i l * κ * κ'⁻¹ * (wb i l)⁻¹ := by rw [h]; group
    rw [this]; group
  have e2 : uni u * bl a d = uni u' * bl a' d' * (wb i l * κ * κ'⁻¹ * (wb i l)⁻¹)⁻¹ := by rw [e1]; group
  have b1 := par_blocks u u' a a' d d' _ e1
  have b2 := par_blocks u' u a' a d' d _ e2
  have k1 := ((hc k (i + l)).ko v _).1 hN
  have k2 := ((hc k (i + l)).ko v _).1 (inv_mem hN)
  have i1 : (a⁻¹ * a')⁻¹ = a'⁻¹ * a := by group
  have i2 : (d⁻¹ * d')⁻¹ = d'⁻¹ * d := by group
  constructor
  · rw [(hc k i).ko]
    intro r s
    refine ⟨by rw [b1.1]; exact (k1 _ _).1, ?_⟩
    show ‖((a⁻¹ * a')⁻¹).val r s‖ ≤ 1
    rw [i1, b2.1]; exact (k2 _ _).1
  · rw [(hc k l).ko]
    intro r s
    refine ⟨by rw [b1.2]; exact (k1 _ _).1, ?_⟩
    show ‖((d⁻¹ * d')⁻¹).val r s‖ ≤ 1
    rw [i2, b2.2]; exact (k2 _ _).1
theorem logDet_eq_zero_of_integral_everywhere (hb : St_bas) (hl : AllIdeleLogNormProperties) (κ : G k n) (h1 : glInfiniteComponent κ = 1) (h2 : ∀ v, gv v κ ∈ KO v n) : lnd κ = 0 := by
  unfold lnd
  rw [(hl k).fin _ ∅ (by rw [GeneralLinearForms.GodementJacquet.TotallyRealIwasawaDecomposition.pinf_det_eq_det_ginf₂, h1]; simp) (fun v _ => by rw [GeneralLinearForms.GodementJacquet.TotallyRealIwasawaDecomposition.pv_det_eq_det_gv]; exact GeneralLinearForms.GodementJacquet.TotallyRealIwasawaDecomposition.norm_det_eq_one_of_mem_KO₄ (hb k) v _ (h2 v))]
  simp
theorem logNormDet_mul₄ (hl : AllIdeleLogNormProperties) (g h : G k n) : lnd (g * h) = lnd g + lnd h := by
  unfold lnd; rw [map_mul, (hl k).mul]
theorem near_k (hb : St_bas) (hc : St_cmp) (S : Finset (Pl k)) (M : (Ad k)ˣ) (hM : IsModulus₂ S M) (κ : G k n) (h1 : glInfiniteComponent κ = 1) (h2 : ∀ v, gv v κ ∈ KO v n) (h3 : ∀ v ∈ S, gv v κ = 1) : Near Set.univ 0 M κ := by
  refine ⟨by rw [h1]; simp, fun v hv => absurd (Set.mem_univ v) hv, fun v => ⟨h2 v, fun a b => ?_⟩⟩
  by_cases hv : v ∈ S
  · rw [h3 v hv]; simp
  · rw [hM.2.2 v (by simpa using hv), Matrix.sub_apply]
    have q := (((hc k n).ko v _).1 (h2 v) a b).1
    have := ((hb k).nrm v ((gv v κ).val a b)).2.2 (-(1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b)
    rw [sub_eq_add_neg]
    refine this.2.trans (max_le q ?_)
    rw [norm_neg, Matrix.one_apply]; split_ifs <;> simp

end GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
