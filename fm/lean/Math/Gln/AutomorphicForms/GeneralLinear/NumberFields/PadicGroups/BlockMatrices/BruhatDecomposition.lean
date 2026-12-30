import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.BlockMatrices.BlockDecomposition

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Pairs
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties transposeInverse₃ up)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' k i j : ℕ} {g u y w : GLv v n} {e : Level v}

variable (v) in
def permUnit (σ : Equiv.Perm (Fin n)) : GLv v n := ⟨(1 : Matrix _ _ (kv v)).submatrix σ id, (1 : Matrix _ _ (kv v)).submatrix id σ,
  (submatrix_mul_equiv _ _ _ (.refl _) _).trans (by simp), (submatrix_mul_equiv ..).trans (by simp)⟩
section
variable (σ : Equiv.Perm (Fin n)) (g : GLv v n) (a b : Fin n)
theorem permUnit_apply : (permUnit v σ).val a b = if σ a = b then 1 else 0 := one_apply
theorem permUnit_mul_apply : (permUnit v σ * g).val a b = g.val (σ a) b := by simp [mul_apply, permUnit_apply]
theorem mul_permUnit_inv_apply : (g * (permUnit v σ)⁻¹).val a b = g.val a (σ b) := by simp [mul_apply, show ∀ a b, (permUnit v σ)⁻¹.val a b = if a = σ b then 1 else 0 from fun _ _ => one_apply, -coe_units_inv]
theorem permUnit_conj : (permUnit v σ * g * (permUnit v σ)⁻¹).val a b = g.val (σ a) (σ b) := by rw [mul_permUnit_inv_apply, permUnit_mul_apply]
theorem permUnit_inv : (permUnit v σ)⁻¹ = permUnit v σ⁻¹ := Units.ext (Matrix.ext fun a b => by rw [permUnit_apply]; simp only [Equiv.Perm.inv_eq_iff_eq]; exact one_apply)
theorem transposeInv_permUnit : transposeInverse₃ (permUnit v σ) = permUnit v σ := Units.ext (Matrix.ext fun a b => by rw [permUnit_apply]; simp only [eq_comm (b := b)]; exact one_apply)
theorem permUnit_conj_diagonalUnit (t : Fin n → (kv v)ˣ) : permUnit v σ * dg t * (permUnit v σ)⁻¹ = dg fun a => t (σ a) := Units.ext (Matrix.ext fun a b => by rw [permUnit_conj]; simp [dg, diagonal_apply])
theorem permUnit_mem_maximalCompact : permUnit v σ ∈ KO v n := mem_integralGL_iff_norm_inv_le_one.2 fun _ _ => ⟨entry_one _ _, entry_one _ _⟩
end
def shufflePerm (hi : i ≤ m) (hj : m + j ≤ n) : Equiv.Perm (Fin n) where
  toFun r := ⟨if r.val < i ∨ m + j ≤ r.val then r.val else if r.val < m then r.val + j else r.val - m + i, by have := r.2; split_ifs <;> omega⟩
  invFun c := ⟨if c.val < i ∨ m + j ≤ c.val then c.val else if c.val < i + j then c.val - i + m else c.val - j, by have := c.2; split_ifs <;> omega⟩
  left_inv r := Fin.ext (by dsimp only; split_ifs <;> omega)
  right_inv r := Fin.ext (by dsimp only; split_ifs <;> omega)
theorem shufflePerm_val (hi : i ≤ m) (hj : m + j ≤ n) (r) :
    (shufflePerm hi hj r).val = if r.val < i ∨ m + j ≤ r.val then r.val else if r.val < m then r.val + j else r.val - m + i := rfl
theorem shufflePerm_cases (hi : i ≤ m) (hj : m + j ≤ n) (r) : (r.val < i ∨ m + j ≤ r.val) ∧ (shufflePerm hi hj r).val = r.val ∨
    i ≤ r.val ∧ r.val < m ∧ (shufflePerm hi hj r).val = r.val + j ∨ m ≤ r.val ∧ r.val < m + j ∧ (shufflePerm hi hj r).val + m = r.val + i := by
  rw [shufflePerm_val]; split_ifs <;> omega
variable (v) in
def shuffleElement (hi : i ≤ m) (hj : m + j ≤ n) : GLv v n := permUnit v (shufflePerm hi hj)
theorem shuffleElement_val (hi : i ≤ m) (hj : m + j ≤ n) : (shuffleElement v hi hj).val = shuffle m i j := Matrix.ext fun a b => by simp only [shuffleElement, permUnit_apply, Fin.ext_iff, shuffle, of_apply, eq_comm (a := b.val), shufflePerm_val]
theorem eq_shuf_of_val_eq_shuffle (hi : i ≤ m) (hj : m + j ≤ n) (h : w.val = shuffle m i j) : w = shuffleElement v hi hj := Units.ext (h.trans (shuffleElement_val hi hj).symm)
theorem shuffle_mem_KO (hi : i ≤ m) (hj : m + j ≤ n) : shuffleElement v hi hj ∈ KO v n := permUnit_mem_maximalCompact _
theorem shuffle_self_eq_one (hj : m + j ≤ n) : shuffleElement v le_rfl hj = 1 := Units.ext (Matrix.ext fun a b => by
  rw [shuffleElement, permUnit_apply, show shufflePerm le_rfl hj a = a by have := shufflePerm_cases le_rfl hj a; omega]; rfl)
theorem shuffle_zero_eq_one (hi : i ≤ m) (hj : m + 0 ≤ n) : shuffleElement v hi hj = 1 := Units.ext (Matrix.ext fun a b => by
  rw [shuffleElement, permUnit_apply, show shufflePerm hi hj a = a by have := shufflePerm_cases hi hj a; omega]; rfl)
theorem shuffle_conj_dia (h : m + m' = n) (hi : i ≤ m) (hj : m + j ≤ n) (z : (kv v)ˣ) : shuffleElement v hi hj * blockScalarDiagonal (i + j) z * (shuffleElement v hi hj)⁻¹ = bd h (blockScalarDiagonal i z, blockScalarDiagonal j z) := by
  rw [dia_eq_diagonal_ite₂, shuffleElement, permUnit_conj_diagonalUnit, diagonal_eq_blockDiagonal h, dia_eq_diagonal_ite₂, dia_eq_diagonal_ite₂]
  congr 3 <;> ext1 a <;> congr 1 <;> apply propext
  · have := shufflePerm_cases hi hj (lo h a); rw [lo_val] at this; omega
  · have := shufflePerm_cases hi hj (LocalBijection.hi h a); rw [hi_val] at this; omega
theorem exists_blocks_shuffle_conj_uni (h : m + m' = n) (hi : i ≤ m) (hj : m + j ≤ n) (z : Blk n (i + j) → kv v) (hz : ∀ p, i ≤ p.1.1.val → p.1.2.val < m + j → z p = 0) :
    ∃ a ∈ upper i, ∃ b ∈ upper j, Blocks h (shuffleElement v hi hj * uni z * (shuffleElement v hi hj)⁻¹) a b := by
  have e (a b : Fin n) (c : ¬ (a.val < i ∧ i ≤ b.val) ∧ ¬ (m ≤ a.val ∧ a.val < m + j ∧ m + j ≤ b.val)) : (shuffleElement v hi hj * uni z * (shuffleElement v hi hj)⁻¹).val a b = if a = b then 1 else 0 := by
    rw [shuffleElement, permUnit_conj, uni_apply]
    split
    · rename_i d
      rw [hz, ite_eq_right] <;> simp only [shufflePerm_val] at d ⊢ <;> split_ifs at d ⊢ <;> omega
    · simp
  obtain ⟨a, b, H⟩ := exists_blocks h ((mem_parab_iff h).2 fun a b => (e _ _ (by simp; omega)).trans (by simp))
  exact ⟨a, mem_upper.2 fun r c d => by rw [← (blocks_iff.1 H).2.1, e _ _ (by simp only [lo_val]; omega)]; simp,
    b, mem_upper.2 fun r c d => by rw [← (blocks_iff.1 H).2.2, e _ _ (by simp only [hi_val]; omega)]; simp, H⟩
variable (v) in
def swapUnit (h : m + m' = n) : GLv v n := shuffleElement v m.zero_le h.le
section
variable (h : m + m' = n) (h' : m' + m = n)
theorem swapUnit_val : (swapUnit v h).val = shuffle m 0 m' := shuffleElement_val _ _
theorem swapUnit_mem_maximalCompact : swapUnit v h ∈ KO v n := shuffle_mem_KO _ _
theorem swap_lo (a) : shufflePerm m.zero_le h.le (lo h a) = hi h' a := Fin.ext (by have := shufflePerm_cases m.zero_le h.le (lo h a); rw [lo_val] at this; rw [hi_val]; omega)
theorem swap_hi (b) : shufflePerm m.zero_le h.le (hi h b) = lo h' b := Fin.ext (by have := shufflePerm_cases m.zero_le h.le (hi h b); rw [hi_val] at this; rw [lo_val]; omega)
theorem swapUnit_inv : (swapUnit v h)⁻¹ = swapUnit v h' := (permUnit_inv _).trans (congrArg _ (inv_eq_of_mul_eq_one_left (Equiv.ext (by simp [forall_lo_hi h, swap_lo h h', swap_hi h h', swap_lo h' h, swap_hi h' h]))))
theorem swapUnit_bd (a : GLv v m) (b : GLv v m') : swapUnit v h * bd h' (b, a) * (swapUnit v h)⁻¹ = bd h (a, b) := Units.ext (Matrix.ext (by simp only [swapUnit, shuffleElement, permUnit_conj]; simp [forall_lo_hi h, swap_lo h h', swap_hi h h', bd_val]))
theorem swapUnit_parab : swapUnit v h * g * (swapUnit v h)⁻¹ ∈ parab m ↔ g ∈ parabBar m' := by
  have h' := (add_comm m' m).trans h
  simp only [mem_parab_iff h, mem_parabBar_iff h', swapUnit, shuffleElement, permUnit_conj, swap_lo h h', swap_hi h h']
theorem swapUnit_parabBar : swapUnit v h * g * (swapUnit v h)⁻¹ ∈ parabBar m ↔ g ∈ parab m' := by
  have h' := (add_comm m' m).trans h
  simp only [mem_parab_iff h', mem_parabBar_iff h, swapUnit, shuffleElement, permUnit_conj, swap_lo h h', swap_hi h h']
theorem swapUnit_upper : swapUnit v h * g * (swapUnit v h)⁻¹ ∈ upper m ↔ g ∈ lower m' := by
  have h' := (add_comm m' m).trans h
  rw [mem_upper, mem_lower]
  conv_lhs => simp only [forall_lo_hi h, swapUnit, shuffleElement, permUnit_conj, swap_lo h h', swap_hi h h']
  simp [forall_lo_hi h', and_comm]
theorem swapUnit_lower : swapUnit v h * g * (swapUnit v h)⁻¹ ∈ lower m ↔ g ∈ upper m' := by rw [← transposeInv_mem_upper_iff, transposeInv_mul, transposeInv_mul, transposeInv_inv, show transposeInverse₃ (swapUnit v h) = swapUnit v h from transposeInv_permUnit _, swapUnit_upper, transposeInv_mem_lower_iff]
theorem openCell_unique {y' : GLv v n} (hy : y ∈ parab m) (hy' : y' ∈ parab m) {z z' : Blk n m' → kv v} (H : y * (swapUnit v h * uni z) = y' * (swapUnit v h * uni z')) : y = y' ∧ z = z' := by
  have : uni z * (uni z')⁻¹ = (1 : GLv v n) := eq_one_of_upper ((upperGrp m').mul_mem (uni_mem_upper z) ((upperGrp m').inv_mem (uni_mem_upper z'))) ((swapUnit_parab h).1 (by
    convert mul_mem (inv_mem hy) hy' using 1
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc _ (uni z), ← mul_assoc, ← mul_assoc, H]; group))
  obtain rfl := uni_injective (mul_inv_eq_one.1 this)
  exact ⟨mul_right_cancel H, rfl⟩
end

theorem cornerRank_left (hy : y ∈ parab m) : cornerRank m k (y * g) = cornerRank m k g := by
  have (y g : GLv v n) (hy : y ∈ parab m) : cornerRank m k (y * g) ≤ cornerRank m k g := by
    refine le_of_eq_of_le (congrArg rank (Matrix.ext fun a b => ?_)) (rank_mul_le_right (of fun a b => if m ≤ a.val then y.val a b else 0) _)
    simp only [Units.val_mul, mul_apply, of_apply]
    by_cases c : m ≤ a.val <;> by_cases d : b.val < k <;> simp only [c, d, and_true, and_false, ite_true, ite_false, zero_mul, mul_zero, Finset.sum_const_zero]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with e
    exacts [rfl, by rw [mem_parab.1 hy a r (by omega) c, zero_mul, zero_mul]]
  exact (this y g hy).antisymm (by simpa using this y⁻¹ (y * g) (inv_mem hy))
theorem cornerRank_right (hy : y ∈ parab k) : cornerRank m k (g * y) = cornerRank m k g := by
  have (y g : GLv v n) (hy : y ∈ parab k) : cornerRank m k (g * y) ≤ cornerRank m k g := by
    refine le_of_eq_of_le (congrArg rank (Matrix.ext fun a b => ?_)) (rank_mul_le_left _ (of fun a b => if b.val < k then y.val a b else 0))
    simp only [Units.val_mul, mul_apply, of_apply]
    by_cases c : m ≤ a.val <;> by_cases d : b.val < k <;> simp only [c, d, true_and, false_and, ite_true, ite_false, zero_mul, mul_zero, Finset.sum_const_zero]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with e
    exacts [rfl, by rw [mem_parab.1 hy r b d (by omega), mul_zero, mul_zero]]
  exact (this y g hy).antisymm (by simpa using this y⁻¹ (g * y) (inv_mem hy))
theorem cornerRank_le_card (S : Finset (Fin n)) (h : ∀ a ∉ S, m ≤ a.val → ∀ b : Fin n, b.val < k → g.val a b = 0) : cornerRank m k g ≤ S.card := rank_le_card_of_support_subset _ S fun a ha => by_contra fun c => ha (funext fun b => ite_eq_right_iff.2 fun d => h a c d.1 b d.2)
theorem cornerRank_le (h : m + m' = n) : cornerRank m k g ≤ m' := (cornerRank_le_card (Finset.univ.image (hi h)) (by simp [forall_lo_hi h, fun i : Fin m => i.2.not_ge])).trans (Finset.card_image_le.trans (by simp))
theorem cornerRank_shuffle_unit (hi : i ≤ m) (hj : m + j ≤ n) : cornerRank m (i + j) (shuffleElement v hi hj) = j := by
  let r (a : Fin j) : Fin n := ⟨m + a, by omega⟩
  refine le_antisymm ((cornerRank_le_card (Finset.univ.image r) fun a c d b e => ?_).trans (Finset.card_image_le.trans (by simp)))
    (le_of_eq_of_le ?_ (rank_submatrix_le _ r fun a => shufflePerm hi hj (r a)))
  · have : m + j ≤ a.val := le_of_not_gt fun f => c (Finset.mem_image.2 ⟨⟨a - m, by omega⟩, Finset.mem_univ _, Fin.ext (by simp only [r]; omega)⟩)
    rw [shuffleElement, permUnit_apply, ite_eq_right]
    simp only [Fin.ext_iff, shufflePerm_val]; split_ifs <;> omega
  · refine ((congrArg rank (Matrix.ext fun a b => ?_)).trans (rank_one.trans (Fintype.card_fin j))).symm
    rw [submatrix_apply, of_apply, ite_eq_left, shuffleElement, permUnit_apply, one_apply]
    · simp [r, Fin.ext_iff (n := j)]
    · simp only [r, shufflePerm_val]; split_ifs <;> omega
theorem cornerRank_eq_zero : cornerRank m k g = 0 ↔ ∀ a b : Fin n, m ≤ a.val → b.val < k → g.val a b = 0 := by
  refine ⟨fun h a b c d => by_contra fun e => ?_, fun h => Nat.le_zero.1 (cornerRank_le_card ∅ fun a _ c b d => h a b c d)⟩
  have := (rank_submatrix_le _ (fun _ : Unit => a) fun _ : Unit => b).trans h.le
  rw [rank_of_det_ne_zero (by simpa [c, d] using e)] at this
  simp at this
theorem exists_adapted {F V : Type} [Field F] [AddCommGroup V] [Module F V] (W : ℕ → Submodule F V) (n : ℕ)
    (h : ∀ t < n, ∀ x : Fin t → V, LinearIndependent F x → (∀ a, x a ∈ W a.val) → ¬ W t ≤ Submodule.span F (Set.range x)) : ∃ x : Fin n → V, LinearIndependent F x ∧ ∀ a, x a ∈ W a.val := by
  induction n with
  | zero => exact ⟨0, linearIndependent_empty_type, (·.elim0)⟩
  | succ n ih =>
    obtain ⟨x, a, b⟩ := ih fun t ht => h t (by omega)
    obtain ⟨y, c, d⟩ := SetLike.not_le_iff_exists.1 (h n n.lt_succ_self x a b)
    exact ⟨Fin.snoc x y, linearIndependent_finSnoc.2 ⟨a, d⟩, Fin.lastCases (by simpa using c) (by simpa using b)⟩
open Module Submodule in
theorem exists_adapted_two {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] (N U : Submodule F V) (hV : finrank F V = n) (hN : finrank F N = m) (hU : finrank F U = k) :
    ∃ i j, i ≤ m ∧ m + j ≤ n ∧ i + j = k ∧ ∃ x : Fin n → V, LinearIndependent F x ∧ ∀ a, (a.val < k → x a ∈ U) ∧ (a.val < i ∨ k ≤ a.val ∧ a.val < m + j → x a ∈ N) := by
  have s := finrank_sup_add_finrank_inf_eq N U
  have s1 := finrank_mono (inf_le_left : N ⊓ U ≤ N)
  have s2 := finrank_mono (inf_le_right : N ⊓ U ≤ U)
  have s3 := finrank_le (N ⊔ U)
  obtain ⟨i, e⟩ : ∃ i, finrank F ↥(N ⊓ U) = i := ⟨_, rfl⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = i + j := ⟨k - i, by omega⟩
  let W (t : ℕ) := if t < i then N ⊓ U else if t < i + j then U else if t < m + j then N else ⊤
  have WU (t) (ht : t < i + j) : W t ≤ U := by simp only [W]; split_ifs; exacts [inf_le_right, le_rfl]
  obtain ⟨x, a, b⟩ := exists_adapted W n fun t ht x a b c => by
    have d (S) (c : S ≤ span F (Set.range x)) := (finrank_mono c).trans_eq ((finrank_span_eq_card a).trans (Fintype.card_fin t))
    simp only [W] at c
    split_ifs at c with c1 c2 c3 <;> have := d _ c
    · omega
    · omega
    · have f : span F (Set.range (x ∘ Fin.castLE (not_lt.1 c2))) = U := eq_of_le_of_finrank_eq (span_le.2 (Set.range_subset_iff.2 fun r => WU _ r.2 (b (r.castLE (not_lt.1 c2)))))
        (by rw [finrank_span_eq_card (a.comp _ (Fin.castLE_injective _)), Fintype.card_fin, hU])
      have := d _ (sup_le c (f.ge.trans (span_mono (Set.range_comp_subset_range _ _))))
      omega
    · rw [finrank_top] at this; omega
  refine ⟨i, j, by omega, by omega, rfl, x, a, fun r => ⟨fun c => WU _ c (b r), fun c => (?_ : W r ≤ N) (b r)⟩⟩
  simp only [W]
  split_ifs <;> first | omega | simp
theorem exists_bruhat_decomposition_shuffle (h : m + m' = n) (hk : k ≤ n) (g : GLv v n) : ∃ (i j : ℕ) (hi : i ≤ m) (hj : m + j ≤ n), i + j = k ∧ ∃ y ∈ parab m, ∃ p ∈ parab k, g = y * shuffleElement v hi hj * p := by
  have key (g : GLv v n) (k) (hk : k ≤ n) : ∃ N : Submodule (kv v) (Fin n → kv v), Module.finrank (kv v) N = k ∧ ∀ x ∈ N, ∀ a, k ≤ a.val → (g.val *ᵥ x) a = 0 := by
    refine ⟨_, (finrank_span_eq_card ((linearIndependent_cols_iff_isUnit.2 g⁻¹.isUnit).comp _ (Fin.castLE_injective hk))).trans (Fintype.card_fin k), fun x hx a ha => ?_⟩
    refine (Submodule.span_le (p := LinearMap.ker (LinearMap.proj a ∘ₗ g.val.mulVecLin))).2 ?_ hx
    rintro _ ⟨b, rfl⟩
    exact (congrFun₂ g.val_inv a (b.castLE hk)).trans (one_apply_ne fun e => by have := congrArg Fin.val e; simp at this; omega)
  obtain ⟨N, hN, N0⟩ := key g m (by omega)
  obtain ⟨U, hU, U0⟩ := key 1 k hk
  obtain ⟨i, j, hi, hj, e, x, a, b⟩ := exists_adapted_two N U (Module.finrank_fin_fun _) hN hU
  obtain ⟨p, hp⟩ := (linearIndependent_cols_iff_isUnit (A := (of x)ᵀ)).1 a
  refine ⟨i, j, hi, hj, e, g * p * (shuffleElement v hi hj)⁻¹, mem_parab.2 fun r c d f => ?_, p⁻¹, inv_mem (mem_parab.2 fun r c d f => ?_), by group⟩
  · rw [shuffleElement, mul_permUnit_inv_apply, Units.val_mul, hp]
    exact N0 _ ((b _).2 (by have := shufflePerm_cases hi hj c; omega)) r f
  · simpa [hp] using U0 _ ((b c).1 d) r f
theorem openCell (h : m + m' = n) : cornerRank m m' g = m' ↔ ∃ y ∈ parab m, ∃ z : Blk n m' → kv v, g = y * (swapUnit v h * uni z) := by
  refine ⟨fun H => ?_, ?_⟩
  · obtain ⟨i, j, hi, hj, e, y, hy, p, hp, rfl⟩ := exists_bruhat_decomposition_shuffle h (by omega : m' ≤ n) g
    subst e
    rw [cornerRank_right hp, cornerRank_left hy, cornerRank_shuffle_unit] at H
    obtain rfl : i = 0 := by omega
    obtain ⟨d, a, -, ⟨z, b⟩, -⟩ := parab_split hp
    refine ⟨_, mul_mem hy ((swapUnit_parab h).2 (mem_diagBlocks.1 a).2), z, ?_⟩
    rw [show uni z = _ from b, show swapUnit v h = shuffleElement v hi hj from eq_shuf_of_val_eq_shuffle hi hj (by rw [swapUnit_val, zero_add])]; group
  · rintro ⟨y, hy, z, rfl⟩
    rw [cornerRank_left hy, cornerRank_right (parab_of_upper _ (uni_mem_upper z))]
    simpa using! cornerRank_shuffle_unit (v := v) m.zero_le h.le

end GeneralLinearForms.LocalBijection
