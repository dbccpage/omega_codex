import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.BlockMatrices.IwasawaCartan

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Pairs
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties transposeInverse₃ up)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' k : ℕ} {e : Level v}

section
variable (h : m + m' = n)
def lo (i : Fin m) : Fin n := ⟨i, by omega⟩
def hi (j : Fin m') : Fin n := ⟨m + j, by omega⟩
def blockIndexEquiv₂ : Fin m ⊕ Fin m' ≃ Fin n := finSumFinEquiv.trans (finCongr h)
@[simp] theorem lo_val (i) : (lo h i).val = i := rfl
@[simp] theorem hi_val (j) : (hi h j).val = m + j := rfl
@[simp] theorem blockIndexEquiv_inl (i) : blockIndexEquiv₂ h (.inl i) = lo h i := rfl
@[simp] theorem blockIndexEquiv_inr (j) : blockIndexEquiv₂ h (.inr j) = hi h j := rfl
@[simp] theorem lo_inj {i i'} : lo h i = lo h i' ↔ i = i' := by simp [Fin.ext_iff]
@[simp] theorem hi_inj {j j'} : hi h j = hi h j' ↔ j = j' := by simp [Fin.ext_iff]
@[simp] theorem lo_ne_hi (i j) : lo h i ≠ hi h j := fun e => by have := congrArg Fin.val e; simp at this; omega
@[simp] theorem hi_ne_lo (i j) : hi h j ≠ lo h i := (lo_ne_hi h i j).symm
theorem lo_or_hi (a : Fin n) : (∃ i, a = lo h i) ∨ ∃ j, a = hi h j := by
  rcases (blockIndexEquiv₂ h).surjective a with ⟨i | j, rfl⟩
  exacts [.inl ⟨i, rfl⟩, .inr ⟨j, rfl⟩]
theorem forall_lo_hi {P : Fin n → Prop} : (∀ a, P a) ↔ (∀ i, P (lo h i)) ∧ ∀ j, P (hi h j) := (blockIndexEquiv₂ h).surjective.forall.trans Sum.forall
theorem sum_lo_hi {M : Type} [AddCommMonoid M] (f : Fin n → M) : ∑ a, f a = ∑ i, f (lo h i) + ∑ j, f (hi h j) := by rw [← (blockIndexEquiv₂ h).sum_comp, Fintype.sum_sum_type]; rfl
theorem mem_parab_iff {g : GLv v n} : g ∈ parab m ↔ ∀ i j, g.val (hi h i) (lo h j) = 0 := by simp [mem_parab, forall_lo_hi h, fun i : Fin m => i.2.not_ge]
theorem mem_parabBar_iff {g : GLv v n} : g ∈ parabBar m ↔ ∀ i j, g.val (lo h i) (hi h j) = 0 := by simp [mem_parabBar, forall_lo_hi h, fun i : Fin m => i.2.not_ge]
def blockMatrix₂ (A : Matrix (Fin m) (Fin m) (kv v)) (B : Matrix (Fin m) (Fin m') (kv v)) (C : Matrix (Fin m') (Fin m) (kv v)) (D : Matrix (Fin m') (Fin m') (kv v)) :
    Matrix (Fin n) (Fin n) (kv v) := (fromBlocks A B C D).submatrix (blockIndexEquiv₂ h).symm (blockIndexEquiv₂ h).symm
section
variable (A A' : Matrix (Fin m) (Fin m) (kv v)) (B B' : Matrix (Fin m) (Fin m') (kv v)) (C C' : Matrix (Fin m') (Fin m) (kv v)) (D D' : Matrix (Fin m') (Fin m') (kv v))
theorem blockMatrix_blockIndexEquiv (i j) : blockMatrix₂ h A B C D (blockIndexEquiv₂ h i) (blockIndexEquiv₂ h j) = fromBlocks A B C D i j := by simp only [blockMatrix₂, submatrix_apply, Equiv.symm_apply_apply]
@[simp] theorem blockMatrix_apply_upper_left (i j) : blockMatrix₂ h A B C D (lo h i) (lo h j) = A i j := blockMatrix_blockIndexEquiv h A B C D (.inl i) (.inl j)
@[simp] theorem blockMatrix_apply_upper_right (i j) : blockMatrix₂ h A B C D (lo h i) (hi h j) = B i j := blockMatrix_blockIndexEquiv h A B C D (.inl i) (.inr j)
@[simp] theorem blockMatrix_apply_lower_left (i j) : blockMatrix₂ h A B C D (hi h i) (lo h j) = C i j := blockMatrix_blockIndexEquiv h A B C D (.inr i) (.inl j)
@[simp] theorem blockMatrix_apply_lower_right (i j) : blockMatrix₂ h A B C D (hi h i) (hi h j) = D i j := blockMatrix_blockIndexEquiv h A B C D (.inr i) (.inr j)
theorem blockMatrix_mul₂ : blockMatrix₂ h A B C D * blockMatrix₂ h A' B' C' D' = blockMatrix₂ h (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D') := by simp only [blockMatrix₂, submatrix_mul_equiv, fromBlocks_multiply]
theorem blockMatrix_one₂ : blockMatrix₂ h 1 0 0 1 = (1 : Matrix _ _ (kv v)) := by simp [blockMatrix₂]
theorem blockMatrix_inj : blockMatrix₂ h A B C D = blockMatrix₂ h A' B' C' D' ↔ A = A' ∧ B = B' ∧ C = C' ∧ D = D' := (reindex (blockIndexEquiv₂ h) (blockIndexEquiv₂ h)).apply_eq_iff_eq.trans fromBlocks_inj
theorem blockMatrix_transpose : (blockMatrix₂ h A B C D)ᵀ = blockMatrix₂ h Aᵀ Cᵀ Bᵀ Dᵀ := by simp only [blockMatrix₂, transpose_submatrix, fromBlocks_transpose]
theorem det_blockMatrix : (blockMatrix₂ h A B C D).det = (fromBlocks A B C D).det := det_submatrix_equiv_self _ _
end
theorem eq_blockMatrix (x : Matrix (Fin n) (Fin n) (kv v)) : x = blockMatrix₂ h (x.submatrix (lo h) (lo h)) (x.submatrix (lo h) (hi h)) (x.submatrix (hi h) (lo h)) (x.submatrix (hi h) (hi h)) := Matrix.ext (by simp [forall_lo_hi h])
def bt (a : GLv v m) (x : Matrix (Fin m) (Fin m') (kv v)) (b : GLv v m') : GLv v n :=
  ⟨blockMatrix₂ h a.val x 0 b.val, blockMatrix₂ h a⁻¹.val (-(a⁻¹.val * x * b⁻¹.val)) 0 b⁻¹.val, by simp [blockMatrix_mul₂, blockMatrix_one₂, ← Matrix.mul_assoc], by simp [blockMatrix_mul₂, blockMatrix_one₂, Matrix.mul_assoc]⟩
theorem blockTriangular_val (a : GLv v m) (x) (b : GLv v m') : (bt h a x b).val = blockMatrix₂ h a.val x 0 b.val := rfl
theorem blockTriangular_mul (a a' : GLv v m) (x x') (b b' : GLv v m') : bt h a x b * bt h a' x' b' = bt h (a * a') (a.val * x' + x * b'.val) (b * b') := Units.ext (by simp [blockTriangular_val, blockMatrix_mul₂])
def bd : GLv v m × GLv v m' →* GLv v n where
  toFun p := bt h p.1 0 p.2
  map_one' := Units.ext (blockMatrix_one₂ h)
  map_mul' p p' := by simp [blockTriangular_mul]
theorem bd_val (a : GLv v m) (b : GLv v m') : (bd h (a, b)).val = blockMatrix₂ h a.val 0 0 b.val := rfl
theorem bd_mul (a a' : GLv v m) (b b' : GLv v m') : bd h (a * a', b * b') = bd h (a, b) * bd h (a', b') := (bd h).map_mul (a, b) (a', b')
theorem bd_injective : Function.Injective (bd (v := v) h) := fun p p' e => have := (blockMatrix_inj h ..).1 (congrArg Units.val e); Prod.ext (Units.ext this.1) (Units.ext this.2.2.2)
theorem continuous_bd : Continuous (bd (v := v) h) := by
  have c : Continuous fun p => (bd (v := v) h p).val := continuous_matrix (by
    simp only [forall_lo_hi h, show ∀ p, (bd (v := v) h p).val = _ from fun p => bd_val h p.1 p.2, blockMatrix_apply_upper_left, blockMatrix_apply_upper_right, blockMatrix_apply_lower_left, blockMatrix_apply_lower_right]
    exact ⟨fun i => ⟨fun j => (continuous_entry i j).comp continuous_fst, fun j => continuous_const⟩, fun i => ⟨fun j => continuous_const, fun j => (continuous_entry i j).comp continuous_snd⟩⟩)
  exact Units.continuous_iff.2 ⟨c, by simp only [← map_inv]; exact c.comp continuous_inv⟩
theorem bd_left (a : GLv v m) : bd h (a, 1) = up (by omega) a := Units.ext (Matrix.ext (by simp [forall_lo_hi h, bd_val, up_apply, one_apply]))
theorem transposeInv_blockDiagonal (a : GLv v m) (b : GLv v m') : transposeInverse₃ (bd h (a, b)) = bd h (transposeInverse₃ a, transposeInverse₃ b) := Units.ext (by
  show (bd h (a, b))⁻¹.valᵀ = _
  rw [← map_inv, Prod.inv_mk, bd_val, bd_val, blockMatrix_transpose, transpose_zero, transpose_zero]; rfl)
theorem bd_assoc {i j r : ℕ} (h₁ : i + j = m) (h₂ : j + m' = r) (h₃ : i + r = n) (a : GLv v i) (b : GLv v j) (c : GLv v m') : bd h (bd h₁ (a, b), c) = bd h₃ (a, bd h₂ (b, c)) := by
  have e₁ (x) : lo h (lo h₁ x) = lo h₃ x := rfl
  have e₂ (x) : lo h (hi h₁ x) = hi h₃ (lo h₂ x) := rfl
  have e₃ (x) : hi h x = hi h₃ (hi h₂ x) := Fin.ext (by simp; omega)
  refine Units.ext (Matrix.ext ?_)
  simp only [forall_lo_hi h, forall_lo_hi h₁, bd_val, blockMatrix_apply_upper_left, blockMatrix_apply_upper_right, blockMatrix_apply_lower_left, blockMatrix_apply_lower_right]
  simp [e₁, e₂, e₃]
def upperRightBlockEquiv : (Blk n m → kv v) ≃ₗ[kv v] Matrix (Fin m) (Fin m') (kv v) where
  toFun z := of fun i j => z ⟨(lo h i, hi h j), i.2, Nat.le_add_right _ _⟩
  invFun x p := x ⟨p.1.1, p.2.1⟩ ⟨p.1.2 - m, by have := p.1.2.2; have := p.2.2; omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := funext fun p => congrArg z (Subtype.ext (Prod.ext rfl (Fin.ext (Nat.add_sub_cancel' p.2.2))))
  right_inv x := Matrix.ext fun i j => congrArg (x i) (Fin.ext (Nat.add_sub_cancel_left ..))
theorem upperRightBlockEquiv_apply (z : Blk n m → kv v) (i j) : upperRightBlockEquiv h z i j = z ⟨(lo h i, hi h j), i.2, Nat.le_add_right _ _⟩ := rfl
theorem norm_le_iff_upperRightBlockEquiv {z : Blk n m → kv v} {r : ℝ} (hr : 0 ≤ r) : ‖z‖ ≤ r ↔ ∀ i j, ‖upperRightBlockEquiv h z i j‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  exact ⟨fun a i j => a _, fun a p => congrFun ((upperRightBlockEquiv h).symm_apply_apply z) p ▸ a _ _⟩
theorem unipotentBlock_eq_blockTriangular (z : Blk n m → kv v) : (uni z : GLv v n) = bt h 1 (upperRightBlockEquiv h z) 1 := Units.ext (Matrix.ext (by simp [forall_lo_hi h, blockTriangular_val, uni_apply, one_apply, upperRightBlockEquiv_apply, fun i : Fin m => i.2.not_ge]))
theorem bd_uni (a : GLv v m) (b : GLv v m') (z : Blk n m → kv v) : bd h (a, b) * uni z * (bd h (a, b))⁻¹ = uni ((upperRightBlockEquiv h).symm (a.val * upperRightBlockEquiv h z * b⁻¹.val)) := by
  rw [← map_inv, unipotentBlock_eq_blockTriangular h, unipotentBlock_eq_blockTriangular h]; exact Units.ext (by simp [bd_val, blockTriangular_val, blockMatrix_mul₂, -map_inv])
theorem superdiagonalSum_blockTriangular (a : GLv v m) (x) (b : GLv v m') : sup 0 (bt h a x b) = sup 0 a + sup 0 b + ∑ i, ∑ j, if i.val + 1 = m ∧ j.val = 0 then x i j else 0 := by
  simp only [sup, sum_lo_hi h, blockTriangular_val, blockMatrix_apply_upper_left, blockMatrix_apply_upper_right, blockMatrix_apply_lower_left, blockMatrix_apply_lower_right, Finset.sum_add_distrib, lo_val, hi_val, zero_le, true_and, add_assoc, add_right_inj, Matrix.zero_apply, ite_self,
    Finset.sum_const_zero, zero_add]
  rw [add_comm]; congr 3; ext i; congr; ext j; congr 2; apply propext; omega
theorem sup_bd (a : GLv v m) (b : GLv v m') : sup 0 (bd h (a, b)) = sup 0 a + sup 0 b := (superdiagonalSum_blockTriangular h a 0 b).trans (by simp)
theorem diagonal_eq_blockDiagonal (t : Fin n → (kv v)ˣ) : dg t = bd h (dg fun i => t (lo h i), dg fun j => t (hi h j)) := Units.ext (Matrix.ext (by simp [forall_lo_hi h, bd_val, dg, diagonal_apply]))
theorem dia_eq_blockDiagonal_left (hk : k ≤ m) (z : (kv v)ˣ) : blockScalarDiagonal k z = bd h (blockScalarDiagonal k z, 1) := by
  rw [dia_eq_diagonal_ite₂, diagonal_eq_blockDiagonal h, dia_eq_diagonal_ite₂, ← partialScalar_zero z, dia_eq_diagonal_ite₂]; simp [fun j => show ¬ m + j < k by omega]; rfl
theorem dia_eq_blockDiagonal_right (j : ℕ) (z : (kv v)ˣ) : blockScalarDiagonal (m + j) z = bd h (blockScalarDiagonal m z, blockScalarDiagonal j z) := by
  rw [dia_eq_diagonal_ite₂, diagonal_eq_blockDiagonal h, dia_eq_diagonal_ite₂, dia_eq_diagonal_ite₂]; simp [fun i : Fin m => show i < m + j by omega]
theorem blocks_blockTriangular (a : GLv v m) (x) (b : GLv v m') : Blocks h (bt h a x b) a b := ⟨x, Matrix.ext (blockMatrix_blockIndexEquiv h _ _ _ _)⟩
theorem blocks_bd (a : GLv v m) (b : GLv v m') : Blocks h (bd h (a, b)) a b := blocks_blockTriangular h a 0 b
theorem blocks_one : Blocks h (1 : GLv v n) 1 1 := (bd (v := v) h).map_one ▸ blocks_bd h 1 1
theorem bd_mem_diagBlocks (a : GLv v m) (b : GLv v m') : bd h (a, b) ∈ diagBlocks m := by simp [diagBlocks, forall_lo_hi h, bd_val, fun i : Fin m => i.2.not_ge]
end

variable {h : m + m' = n} {g g' u y : GLv v n} {a a' : GLv v m} {b b' : GLv v m'}
theorem blocks_iff_exists_blockTriangular : Blocks h g a b ↔ ∃ x, g = bt h a x b := ⟨fun ⟨x, e⟩ => ⟨x, Units.ext (by rw [blockTriangular_val, blockMatrix₂, ← e]; exact ((reindex (blockIndexEquiv₂ h) (blockIndexEquiv₂ h)).apply_symm_apply _).symm)⟩, fun ⟨x, e⟩ => e ▸ blocks_blockTriangular h a x b⟩
theorem blocks_iff : Blocks h g a b ↔ g ∈ parab m ∧ (∀ i j, g.val (lo h i) (lo h j) = a.val i j) ∧ ∀ i j, g.val (hi h i) (hi h j) = b.val i j := by
  rw [blocks_iff_exists_blockTriangular, mem_parab_iff h]
  refine ⟨by rintro ⟨x, rfl⟩; simp [blockTriangular_val], fun H => ⟨_, Units.ext ((eq_blockMatrix h _).trans ((blockMatrix_inj h ..).2 ⟨Matrix.ext H.2.1, rfl, Matrix.ext H.1, Matrix.ext H.2.2⟩))⟩⟩
theorem Blocks.parab (H : Blocks h g a b) : g ∈ parab m := (blocks_iff.1 H).1
theorem Blocks.mul (H : Blocks h g a b) (H' : Blocks h g' a' b') : Blocks h (g * g') (a * a') (b * b') := by
  obtain ⟨x, rfl⟩ := blocks_iff_exists_blockTriangular.1 H
  obtain ⟨x', rfl⟩ := blocks_iff_exists_blockTriangular.1 H'
  rw [blockTriangular_mul]; exact blocks_blockTriangular ..
theorem Blocks.inv (H : Blocks h g a b) : Blocks h g⁻¹ a⁻¹ b⁻¹ := by
  obtain ⟨x, rfl⟩ := blocks_iff_exists_blockTriangular.1 H
  exact blocks_iff_exists_blockTriangular.2 ⟨_, Units.ext rfl⟩
theorem Blocks.unique (H : Blocks h g a b) (H' : Blocks h g a' b') : a = a' ∧ b = b' := have a := (blocks_iff.1 H).2; have b := (blocks_iff.1 H').2
  ⟨Units.ext (Matrix.ext fun i j => (a.1 i j).symm.trans (b.1 i j)), Units.ext (Matrix.ext fun i j => (a.2 i j).symm.trans (b.2 i j))⟩
theorem Blocks.det (H : Blocks h g a b) : g.val.det = a.val.det * b.val.det := by
  obtain ⟨x, rfl⟩ := blocks_iff_exists_blockTriangular.1 H
  rw [blockTriangular_val, det_blockMatrix, det_fromBlocks_zero₂₁]
theorem Blocks.det' (H : Blocks h g a b) : GeneralLinearGroup.det g = GeneralLinearGroup.det a * GeneralLinearGroup.det b := Units.ext H.det
theorem Blocks.eq_bd (H : Blocks h g a b) (hg : g ∈ diagBlocks m) : g = bd h (a, b) := by
  obtain ⟨x, rfl⟩ := blocks_iff_exists_blockTriangular.1 H
  rw [show x = 0 from Matrix.ext fun i j => by simpa [blockTriangular_val] using (mem_parabBar_iff h).1 (mem_diagBlocks.1 hg).2 i j]; rfl
theorem Blocks.blocks_mem_maximalCompact (H : Blocks h g a b) (hg : g ∈ KO v n) : a ∈ KO v m ∧ b ∈ KO v m' := by
  simp only [mem_integralGL_iff_norm_inv_le_one, ← (blocks_iff.1 H).2.1, ← (blocks_iff.1 H).2.2, ← (blocks_iff.1 H.inv).2.1, ← (blocks_iff.1 H.inv).2.2] at hg ⊢
  exact ⟨fun _ _ => hg _ _, fun _ _ => hg _ _⟩
theorem blockTriangular_mem_grp_iff {x} : bt h a x b ∈ e.grp n ↔ a ∈ e.grp m ∧ b ∈ e.grp m' ∧ ∀ i j, ‖x i j‖ ≤ ‖e.1‖ := by
  simp [Level.mem_grp, forall_lo_hi h, blockTriangular_val, one_apply, forall_and, and_assoc, and_comm]
theorem Blocks.grp (H : Blocks h g a b) (hg : g ∈ e.grp n) : a ∈ e.grp m ∧ b ∈ e.grp m' := by
  obtain ⟨x, rfl⟩ := blocks_iff_exists_blockTriangular.1 H
  exact ⟨(blockTriangular_mem_grp_iff.1 hg).1, (blockTriangular_mem_grp_iff.1 hg).2.1⟩
theorem Blocks.uni_iff (H : Blocks h g a b) : Uni g ↔ Uni a ∧ Uni b := by
  obtain ⟨x, rfl⟩ := blocks_iff_exists_blockTriangular.1 H
  simp only [Uni, Fin.le_def, forall_lo_hi h, lo_val, hi_val]
  simp [blockTriangular_val, fun (i : Fin m) (j : ℕ) => show ¬ m + j ≤ i by omega]
theorem Blocks.lastRow_blocks (H : Blocks h g a b) (hm : 0 < m') : (∀ i, lastRow₄ g (lo h i) = 0) ∧ ∀ j, lastRow₄ g (hi h j) = lastRow₄ b j := by
  obtain ⟨x, rfl⟩ := blocks_iff_exists_blockTriangular.1 H
  subst h
  simp [RankinSelbergDefinitions.lastRow₄, RankinSelbergDefinitions.lastEntry, sum_lo_hi rfl, blockTriangular_val, ite_apply, add_assoc, fun i : Fin m => show ¬ i + 1 = m + m' by omega]
theorem blocks_one_one : Blocks h u 1 1 ↔ u ∈ upper m := blocks_iff_exists_blockTriangular.trans ⟨fun ⟨x, e⟩ => ⟨(upperRightBlockEquiv h).symm x, by simp [e, unipotentBlock_eq_blockTriangular h]⟩, fun ⟨z, e⟩ => ⟨_, e.symm.trans (unipotentBlock_eq_blockTriangular h z)⟩⟩
theorem Blocks.left (H : Blocks h g a b) : g * (bd h (a, b))⁻¹ ∈ upper m := blocks_one_one.1 (by simpa using H.mul (blocks_bd h a b).inv)
theorem Blocks.right (H : Blocks h g a b) : (bd h (a, b))⁻¹ * g ∈ upper m := blocks_one_one.1 (by simpa using (blocks_bd h a b).inv.mul H)
theorem Blocks.stage_left {i j r : ℕ} {h₁ : i + j = m} (h₂ : j + m' = r) (h₃ : i + r = n) {a₁ : GLv v i} {a₂ : GLv v j} (H : Blocks h g a b) (H' : Blocks h₁ a a₁ a₂) :
    ∃ c, Blocks h₃ g a₁ c ∧ Blocks h₂ c a₂ b := by
  have e₁ (x) : lo h₃ x = lo h (lo h₁ x) := rfl
  have e₂ (x) : hi h₃ (lo h₂ x) = lo h (hi h₁ x) := rfl
  have e₃ (x) : hi h₃ (hi h₂ x) = hi h x := Fin.ext (by simp; omega)
  obtain ⟨x, rfl⟩ := blocks_iff_exists_blockTriangular.1 H
  obtain ⟨y, rfl⟩ := blocks_iff_exists_blockTriangular.1 H'
  exact ⟨_, blocks_iff.2 (by simp [mem_parab_iff h₃, forall_lo_hi h₂, blockTriangular_val, e₁, e₂, e₃]), blocks_blockTriangular h₂ a₂ (x.submatrix (hi h₁) id) b⟩
theorem Blocks.stage_right {i j r : ℕ} {h₁ : i + j = m'} (h₂ : m + i = r) (h₃ : r + j = n) {b₁ : GLv v i} {b₂ : GLv v j} (H : Blocks h g a b) (H' : Blocks h₁ b b₁ b₂) :
    ∃ c, Blocks h₃ g c b₂ ∧ Blocks h₂ c a b₁ := by
  have e₁ (x) : hi h₃ x = hi h (hi h₁ x) := Fin.ext (by simp; omega)
  have e₂ (x) : lo h₃ (hi h₂ x) = hi h (lo h₁ x) := rfl
  have e₃ (x) : lo h₃ (lo h₂ x) = lo h x := rfl
  obtain ⟨x, rfl⟩ := blocks_iff_exists_blockTriangular.1 H
  obtain ⟨y, rfl⟩ := blocks_iff_exists_blockTriangular.1 H'
  exact ⟨_, blocks_iff.2 (by simp [mem_parab_iff h₃, forall_lo_hi h₂, blockTriangular_val, e₁, e₂, e₃]), blocks_blockTriangular h₂ a (x.submatrix id (lo h₁)) b₁⟩
theorem blockDiagonal_mem_maximalCompact_iff₂ : bd h (a, b) ∈ KO v n ↔ a ∈ KO v m ∧ b ∈ KO v m' := ⟨(blocks_bd h a b).blocks_mem_maximalCompact, fun H => mem_integralGL_iff_norm_det_eq_one.2 ⟨by simpa [forall_lo_hi h, bd_val] using And.intro (mem_integralGL_iff_norm_det_eq_one.1 H.1).1 (mem_integralGL_iff_norm_det_eq_one.1 H.2).1,
  by rw [(blocks_bd h a b).det, norm_mul, (mem_integralGL_iff_norm_det_eq_one.1 H.1).2, (mem_integralGL_iff_norm_det_eq_one.1 H.2).2, one_mul]⟩⟩
theorem bd_mem_grp : bd h (a, b) ∈ e.grp n ↔ a ∈ e.grp m ∧ b ∈ e.grp m' := blockTriangular_mem_grp_iff.trans (by simp)
variable (h)
theorem exists_blocks (hg : g ∈ parab m) : ∃ a b, Blocks h g a b := by
  have z : g.val.submatrix (hi h) (lo h) = 0 := Matrix.ext ((mem_parab_iff h).1 hg)
  have d := g.det_ne_zero
  rw [eq_blockMatrix h g.val, z, det_blockMatrix, det_fromBlocks_zero₂₁] at d
  exact ⟨.mkOfDetNeZero _ (left_ne_zero_of_mul d), .mkOfDetNeZero _ (right_ne_zero_of_mul d), blocks_iff.2 ⟨hg, fun _ _ => rfl, fun _ _ => rfl⟩⟩
theorem exists_bd (hy : y ∈ diagBlocks m) : ∃ a b, y = bd h (a, b) := have ⟨a, b, H⟩ := exists_blocks h (mem_diagBlocks.1 hy).1; ⟨a, b, H.eq_bd hy⟩
def parabProj : parab (v := v) (n := n) m →* GLv v m × GLv v m' :=
  MonoidHom.mk' (fun g => ((exists_blocks h g.2).choose, (exists_blocks h g.2).choose_spec.choose)) fun g g' => Prod.ext_iff.2
    ((exists_blocks h (g * g').2).choose_spec.choose_spec.unique ((exists_blocks h g.2).choose_spec.choose_spec.mul (exists_blocks h g'.2).choose_spec.choose_spec))
theorem blocks_parabProj (g : parab (v := v) (n := n) m) : Blocks h g.1 (parabProj h g).1 (parabProj h g).2 := (exists_blocks h g.2).choose_spec.choose_spec
theorem blocks_upper_left (hk : k ≤ m) (hu : u ∈ upper k) : ∃ a ∈ upper k, Blocks h u a 1 := by
  obtain ⟨a, b, H⟩ := exists_blocks h (parab_of_upper m hu)
  obtain rfl : b = 1 := Units.ext (Matrix.ext fun i j => by rw [← (blocks_iff.1 H).2.2, mem_upper.1 hu _ _ (by simp; omega)]; simp [one_apply])
  exact ⟨a, mem_upper.2 fun i j c => by rw [← (blocks_iff.1 H).2.1, mem_upper.1 hu _ _ c]; simp, H⟩
theorem blocks_upper_right {j : ℕ} (hu : u ∈ upper (m + j)) : ∃ b ∈ upper j, Blocks h u 1 b := by
  obtain ⟨a, b, H⟩ := exists_blocks h (parab_of_upper m hu)
  obtain rfl : a = 1 := Units.ext (Matrix.ext fun i l => by rw [← (blocks_iff.1 H).2.1, mem_upper.1 hu _ _ (by simp; omega)]; simp [one_apply])
  exact ⟨b, mem_upper.2 fun i l c => by rw [← (blocks_iff.1 H).2.2, mem_upper.1 hu _ _ (by simpa using c)]; simp, H⟩
theorem bd_upper_left (ha : a ∈ upper k) : bd h (a, 1) ∈ upper k := mem_upper.2 (by simpa [forall_lo_hi h, bd_val, one_apply] using mem_upper.1 ha)
theorem bd_upper_right {j : ℕ} (hb : b ∈ upper j) : bd h (1, b) ∈ upper (m + j) := mem_upper.2 (by simpa [forall_lo_hi h, bd_val, one_apply] using mem_upper.1 hb)
theorem iwasawa_blocks (g : GLv v n) : ∃ y a b, Blocks h y a b ∧ ∃ κ ∈ KO v n, g = y * κ := have ⟨p, a, b⟩ := iwasawa_parab m g; have ⟨c, d, H⟩ := exists_blocks h a; ⟨p, c, d, H, b⟩
theorem clear_upper (d : GLv v m') (hd : g.val.submatrix (hi h) (hi h) = d.val) : (bt h 1 (g.val.submatrix (lo h) (hi h) * d⁻¹.val) 1)⁻¹ * g ∈ parabBar m := (mem_parabBar_iff h).2 fun i j => by
  have (x : Matrix (Fin m) (Fin m') (kv v)) : ((bt h 1 x 1)⁻¹ * g).val = _ := (congrArg (_ * ·) (eq_blockMatrix h g.val)).trans (blockMatrix_mul₂ ..)
  rw [this, blockMatrix_apply_upper_right, hd]; simp
variable {h}
theorem parab_split (hg : g ∈ parab k) : ∃ y ∈ diagBlocks k, g * y⁻¹ ∈ upper k ∧ y⁻¹ * g ∈ upper k ∧ (g ∈ KO v n → y ∈ KO v n) ∧ ∀ e : Level v, g ∈ e.grp n → y ∈ e.grp n := by
  rcases le_total k n with c | c
  · obtain ⟨a, b, H⟩ := exists_blocks (Nat.add_sub_cancel' c) hg
    exact ⟨_, bd_mem_diagBlocks _ a b, H.left, H.right, fun d => blockDiagonal_mem_maximalCompact_iff₂.2 (H.blocks_mem_maximalCompact d), fun e d => bd_mem_grp.2 (H.grp d)⟩
  · exact ⟨g, by simp [diagBlocks_trivial, upper_trivial, c]⟩
theorem parabBar_split (hg : g ∈ parabBar k) : ∃ y ∈ diagBlocks k, g * y⁻¹ ∈ lower k ∧ y⁻¹ * g ∈ lower k ∧ (g ∈ KO v n → y ∈ KO v n) ∧ ∀ e : Level v, g ∈ e.grp n → y ∈ e.grp n := by
  obtain ⟨y, a, b, c, d, e⟩ := parab_split (transposeInv_mem_parab_iff.2 hg)
  exact ⟨transposeInverse₃ y, transposeInv_mem_diagBlocks_iff.2 a, transposeInv_mem_upper_iff.1 (by rw [transposeInv_mul]; exact b), transposeInv_mem_upper_iff.1 (by rw [transposeInv_mul]; exact c), fun h => transposeInv_mem_KO (d (transposeInv_mem_KO h)), fun l h => transposeInv_mem_congruenceSubgroup (e l (transposeInv_mem_congruenceSubgroup h))⟩
theorem grp_split (k : ℕ) (hg : g ∈ e.grp n) : ∃ u ∈ e.grp n ∩ upper k, u⁻¹ * g ∈ parabBar k := by
  rcases le_total k n with c | c
  · have h := Nat.add_sub_cancel' c
    obtain ⟨d, hd, e'⟩ := exists_Kl e.2.2 (x := g.val.submatrix (hi h) (hi h)) fun i j => by simpa [one_apply] using hg.2 (hi h i) (hi h j)
    refine ⟨_, ⟨blockTriangular_mem_grp_iff.2 ⟨Level.one_mem, Level.one_mem, fun i j => ?_⟩, blocks_one_one.1 (blocks_blockTriangular ..)⟩, clear_upper h d e'.symm⟩
    simpa using entry_mul (norm_nonneg e.1) zero_le_one (x := g.val.submatrix (lo h) (hi h)) (fun i j => by simpa using hg.2 (lo h i) (hi h j)) (mem_integralGL_iff_norm_det_eq_one.1 (inv_mem hd.1)).1 i j
  · exact ⟨1, ⟨Level.one_mem, (upperGrp k).one_mem⟩, mem_parabBar.2 fun a b _ _ => by omega⟩
theorem grp_split' (k : ℕ) (hg : g ∈ e.grp n) : ∃ u ∈ e.grp n ∩ upper k, g * u⁻¹ ∈ parabBar k := have ⟨u, a, b⟩ := grp_split k (Level.inv_mem hg); ⟨u⁻¹, ⟨Level.inv_mem a.1, (upperGrp k).inv_mem a.2⟩, by simpa using inv_mem b⟩
theorem grp_split_lower (k : ℕ) (hg : g ∈ e.grp n) : ∃ u ∈ e.grp n ∩ lower k, u⁻¹ * g ∈ parab k := have ⟨u, a, b⟩ := grp_split k (transposeInv_mem_grp_iff.2 hg); ⟨transposeInverse₃ u, ⟨transposeInv_mem_congruenceSubgroup a.1, transposeInv_mem_lower_iff.2 a.2⟩, transposeInv_mem_parabBar_iff.1 (by rw [transposeInv_mul]; exact b)⟩
theorem iwasawa_upper (k : ℕ) (g : GLv v n) : ∃ u ∈ upper k, ∃ y ∈ diagBlocks k, ∃ κ ∈ KO v n, g = u * y * κ := have ⟨p, a, κ, b, c⟩ := iwasawa_parab k g; have ⟨y, d, e, _⟩ := parab_split a; ⟨_, e, y, d, κ, b, by simp [c]⟩

end GeneralLinearForms.LocalBijection
