import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.WhittakerFunctional
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.UnipotentInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Part02

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellSupportInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (blockDiag_mul₄ blockDiag_one₃)
open GeneralLinearForms.Proofs₂.MirabolicExpansionPart1 (uni_apply blk_apply)

variable {R : Type} [CommRing R] {i n : ℕ}

def io (a : GL (Fin i) R) : GL (Fin (i + 1)) R := (wb i 1)⁻¹ * bl a 1 * wb i 1

theorem lowerEmbedding_val (a : GL (Fin i) R) : (io a).val = reindex (eC i 1) (eC i 1) (fromBlocks 1 0 0 a.val) := by
  rw [io, Units.val_mul, Units.val_mul, blockWeyl_inv_val, blockWeyl_val]
  show _ * reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.val 0 0 (1 : GL (Fin 1) R).val) * _ = _
  simp only [reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem lowerEmbedding_mul (a b : GL (Fin i) R) : io (a * b) = io a * io b := by
  unfold io
  rw [show bl (a * b) (1 : GL (Fin 1) R) = bl a 1 * bl b 1 by rw [← blockDiag_mul₄, mul_one]]
  group

theorem lowerEmbedding_one : io (1 : GL (Fin i) R) = 1 := by
  unfold io; rw [blockDiag_one₃]; group

theorem lowerEmbedding_inv (a : GL (Fin i) R) : io a⁻¹ = (io a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← lowerEmbedding_mul, inv_mul_cancel, lowerEmbedding_one]

theorem bl_mul_wb_mul_io (A a : GL (Fin i) R) (d : GL (Fin 1) R) : bl A d * wb i 1 * io a = bl (A * a) d * wb i 1 := by
  unfold io
  rw [show bl (A * a) d = bl A d * bl a 1 by rw [← blockDiag_mul₄, mul_one]]
  group

def sh (a : GL (Fin i) R) (x : Blk (i + 1) 1 → R) : Blk (i + 1) 1 → R := mx (xm x * a.val)

theorem unipotent_mul_lowerEmbedding (x : Blk (i + 1) 1 → R) (a : GL (Fin i) R) : uni x * io a = io a * uni (sh a x) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, unipotent_val_eq_reindex_swap_fromBlocks, unipotent_val_eq_reindex_swap_fromBlocks, lowerEmbedding_val, sh, xm_mx_cancel]
  simp only [reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem e0 : eC i 1 (Sum.inl 0) = 0 := Fin.ext (by simp [val_eC_inl])
theorem eS (s : Fin i) : eC i 1 (Sum.inr s) = s.succ := Fin.ext (by rw [val_eC_inr]; simp; omega)
theorem f0 (r : Fin i) : (finSumFinEquiv (Sum.inl r) : Fin (i + 1)) = r.castSucc := rfl
theorem fL : (finSumFinEquiv (Sum.inr (0 : Fin 1)) : Fin (i + 1)) = Fin.last i := Fin.ext (by simp)

theorem io_val_succ_succ (a : GL (Fin i) R) (s s' : Fin i) : (io a).val s.succ s'.succ = a.val s s' := by
  rw [lowerEmbedding_val, ← eS, ← eS]; simp
theorem io_val_zero_succ (a : GL (Fin i) R) (s : Fin i) : (io a).val 0 s.succ = 0 := by
  rw [lowerEmbedding_val, ← eS, ← e0]; simp
theorem io_val_succ_zero (a : GL (Fin i) R) (s : Fin i) : (io a).val s.succ 0 = 0 := by
  rw [lowerEmbedding_val, ← eS, ← e0]; simp
theorem io_val_zero_zero (a : GL (Fin i) R) : (io a).val 0 0 = 1 := by
  rw [lowerEmbedding_val, ← e0]; simp

theorem uni_io_of_uni {y : GL (Fin i) R} (h : Uni y) : Uni (io y) := by
  intro a b hab
  induction a using Fin.cases with
  | zero =>
    have : b = 0 := by simpa using hab
    subst this; simp [io_val_zero_zero]
  | succ s =>
    induction b using Fin.cases with
    | zero => simp [io_val_succ_zero, Fin.succ_ne_zero]
    | succ s' => rw [io_val_succ_succ, h s s' (by simpa using hab)]; simp

theorem uni_uni {j : ℕ} (x : Blk n j → R) : Uni (uni x : GL (Fin n) R) := by
  intro a b hab
  rw [uni_apply, blk_apply, dif_neg, add_zero]
  have : b.val ≤ a.val := hab
  omega

theorem superdiagonalSum_lowerEmbedding (y : GL (Fin i) R) : SymmetricFunctions.sup 0 (io y) = SymmetricFunctions.sup 0 y := by
  simp [SymmetricFunctions.sup, Fin.sum_univ_succ, io_val_succ_succ, io_val_zero_succ]

theorem U_mul (hm : MatApi R n) {y y' : GL (Fin n) R} (h : Uni y) (h' : Uni y') : Uni (y * y') :=
  ((hm.z0 _).2.1).2 ((hm.zs 0).2.1 _ _ (((hm.z0 _).2.1).1 h) (((hm.z0 _).2.1).1 h'))
theorem U_inv (hm : MatApi R n) {y : GL (Fin n) R} (h : Uni y) : Uni y⁻¹ :=
  ((hm.z0 _).2.1).2 ((hm.zs 0).2.2 _ (((hm.z0 _).2.1).1 h))
theorem U_one (hm : MatApi R n) : Uni (1 : GL (Fin n) R) := ((hm.z0 _).2.1).2 (hm.zs 0).1

theorem blk_ex (p : Blk (i + 1) 1) : ∃ s : Fin i, p = ⟨(eC i 1 (Sum.inl 0), eC i 1 (Sum.inr s)), by simp [val_eC_inl, val_eC_inr]⟩ := by
  obtain ⟨⟨a, b⟩, h1, h2⟩ := p
  refine ⟨⟨b.val - 1, by have := b.2; simp only at h2; omega⟩, ?_⟩
  refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · rw [val_eC_inl]; simp only at h1; show a.val = 0; omega
  · simp only [val_eC_inr]; simp only at h2; omega

theorem cell_l0 (u : Blk (i + 1) i → R) (A : GL (Fin i) R) (d : GL (Fin 1) R) (x : Blk (i + 1) 1 → R) :
    (uni u * bl A d * wb i 1 * uni x : GL (Fin (i + 1)) R).val (Fin.last i) 0 = d.val 0 0 := by
  rw [bigCell_val_eq_fromBlocks, ← fL, show (0 : Fin (i + 1)) = eC i 1 (Sum.inl 0) from e0.symm]; simp
theorem bigCell_last_succ_entry (u : Blk (i + 1) i → R) (A : GL (Fin i) R) (d : GL (Fin 1) R) (x : Blk (i + 1) 1 → R) (s : Fin i) :
    (uni u * bl A d * wb i 1 * uni x : GL (Fin (i + 1)) R).val (Fin.last i) s.succ = d.val 0 0 * xm x 0 s := by
  rw [bigCell_val_eq_fromBlocks, ← fL, ← eS]; simp [Matrix.mul_apply]

theorem cell_ex {K : Type} [Field K] (g : GL (Fin (i + 1)) K) (h : g.val (Fin.last i) 0 ≠ 0) :
    ∃ (u : Blk (i + 1) i → K) (A : GL (Fin i) K) (d : GL (Fin 1) K) (x : Blk (i + 1) 1 → K), g = uni u * bl A d * wb i 1 * uni x := by
  set M : Matrix (Fin i ⊕ Fin 1) (Fin 1 ⊕ Fin i) K := (reindex finSumFinEquiv (eC i 1)).symm g.val with hM
  have hd : M.toBlocks₂₁.det ≠ 0 := by
    rw [det_fin_one]
    have : M.toBlocks₂₁ 0 0 = g.val (Fin.last i) 0 := by
      simp only [hM, toBlocks₂₁, of_apply, reindex_symm, reindex_apply, submatrix_apply, Equiv.symm_symm]
      rw [fL, e0]
    rwa [this]
  obtain ⟨a, ha⟩ := cell_of g M.toBlocks₁₁ M.toBlocks₁₂ (GeneralLinearGroup.mkOfDetNeZero M.toBlocks₂₁ hd) M.toBlocks₂₂ (by
    show g.val = reindex finSumFinEquiv (eC i 1) (fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂)
    rw [fromBlocks_toBlocks, hM, Equiv.apply_symm_apply])
  exact ⟨_, a, _, _, ha⟩

theorem bl_wl_mul_wb_eq_wl_succ : bl (wl i : GL (Fin i) R) 1 * wb i 1 = wl (i + 1) := by
  apply Units.ext
  rw [Units.val_mul, blockWeyl_val]
  show reindex finSumFinEquiv finSumFinEquiv (fromBlocks (wl i : GL (Fin i) R).val 0 0 (1 : GL (Fin 1) R).val) * _ = _
  simp only [reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  ext r s
  obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
  obtain ⟨s, rfl⟩ := (eC i 1).surjective s
  simp only [submatrix_apply, Equiv.symm_apply_apply]
  rcases r with r | r <;> rcases s with s | s
  · have := Fin.fin_one_eq_zero s; subst this
    rw [f0, e0]; simp [wl, one_apply, Fin.rev_castSucc, Fin.succ_ne_zero]
  · rw [f0, eS]; simp [wl, one_apply, Fin.rev_castSucc]
  · have := Fin.fin_one_eq_zero s; subst this
    have := Fin.fin_one_eq_zero r; subst this
    rw [fL, e0]; simp [wl, one_apply]
  · have := Fin.fin_one_eq_zero r; subst this
    rw [fL, eS]; simp [wl, one_apply, (Fin.succ_ne_zero _).symm]

theorem exists_blockDiagonal_diagonal_eq_diagonal (t : Fin i → Rˣ) (d : GL (Fin 1) R) : ∃ t' : Fin (i + 1) → Rˣ, bl (dg t) d = dg t' := by
  refine ⟨Fin.snoc (α := fun _ => Rˣ) t (GeneralLinearGroup.det d), ?_⟩
  apply Units.ext
  show reindex finSumFinEquiv finSumFinEquiv (fromBlocks (diagonal fun a => (t a : R)) 0 0 d.val) = diagonal _
  ext r s
  obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective s
  rcases r with r | r <;> rcases s with s | s
  · rw [f0, f0]; simp [diagonal_apply]
  · have := Fin.fin_one_eq_zero s; subst this
    rw [f0, fL]; simp [(Fin.castSucc_lt_last r).ne]
  · have := Fin.fin_one_eq_zero r; subst this
    rw [f0, fL]; simp [(Fin.castSucc_lt_last s).ne']
  · have := Fin.fin_one_eq_zero s; subst this
    have := Fin.fin_one_eq_zero r; subst this
    rw [fL]; simp

theorem unipotent_blockDiagonal_one {y : GL (Fin i) R} (h : Uni y) : Uni (bl y (1 : GL (Fin 1) R)) := by
  intro a b hab
  show reindex finSumFinEquiv finSumFinEquiv (fromBlocks y.val 0 0 (1 : GL (Fin 1) R).val) a b = _
  obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective b
  rcases r with r | r <;> rcases s with s | s
  · rw [f0, f0] at hab ⊢
    simp [h r s (by simpa using hab)]
  · have := Fin.fin_one_eq_zero s; subst this
    simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₂, Matrix.zero_apply]
    rw [if_neg]; intro e; have := congrArg Fin.val e; simp at this; have := r.2; omega
  · have := Fin.fin_one_eq_zero r; subst this
    simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₂₁, Matrix.zero_apply]
    rw [if_neg]; intro e; have := congrArg Fin.val e; simp at this; have := s.2; omega
  · have := Fin.fin_one_eq_zero s; subst this
    have := Fin.fin_one_eq_zero r; subst this
    simp

end GeneralLinearForms.Proofs₂.BigCellSupportInduction
