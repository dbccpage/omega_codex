import Gln.ArtinConjecture.AllFields.IwahoriLevel.Defs
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Loc.IwahoriGroup₂
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [NormedField F] {U : Subgroup Fˣ}

theorem diag_val (t : ι → Fˣ) : (diag t).val = Matrix.diagonal fun i => (t i : F) := rfl
theorem perm_apply (w : Equiv.Perm ι) (i j : ι) : (perm w : GL ι F).val i j = if i = w j then 1 else 0 := rfl
theorem mono_apply (t : ι → Fˣ) (w : Equiv.Perm ι) (i j : ι) :
    (diag t * perm w).val i j = if i = w j then (t i : F) else 0 := by simp [diag_val, perm_apply]
theorem mul_mono_apply (a : GL ι F) (t : ι → Fˣ) (w : Equiv.Perm ι) (i j : ι) :
    (a * (diag t * perm w)).val i j = a.val i (w j) * t (w j) := by
  rw [Units.val_mul, Matrix.mul_apply]; simp only [mono_apply]; simp
theorem mono_mul_apply (a : GL ι F) (t : ι → Fˣ) (w : Equiv.Perm ι) (i j : ι) :
    (diag t * perm w * a).val (w i) j = t (w i) * a.val i j := by
  rw [Units.val_mul, Matrix.mul_apply]; simp only [mono_apply]; simp

def columnElimMatrix (p : ι) (c : ι → F) : Matrix ι ι F := .of fun i k => if i = k then 1 else if k = p then c i else 0

theorem columnElimMatrix_mul_apply (p : ι) (c : ι → F) (x : Matrix ι ι F) (i j : ι) :
    (columnElimMatrix p c * x) i j = x i j + if i = p then 0 else c i * x p j := by
  have : ∀ k, columnElimMatrix p c i k * x k j = (if k = i then x i j else 0) + if k = p then (if i = p then 0 else c i * x p j) else 0 := by
    intro k; simp only [columnElimMatrix, Matrix.of_apply]; grind
  simp [Matrix.mul_apply, this, Finset.sum_add_distrib]

theorem columnElimMatrix_mul_neg (p : ι) (c : ι → F) : columnElimMatrix p c * columnElimMatrix p (-c) = 1 := by
  ext i j; rw [columnElimMatrix_mul_apply]; simp only [columnElimMatrix, Matrix.of_apply, Matrix.one_apply, Pi.neg_apply]; grind

def colOp (p : ι) (c : ι → F) : GL ι F := ⟨columnElimMatrix p c, columnElimMatrix p (-c), columnElimMatrix_mul_neg p c, by simpa using columnElimMatrix_mul_neg p (-c)⟩
def rowOp (p : ι) (c : ι → F) : GL ι F := ⟨(columnElimMatrix p c).transpose, (columnElimMatrix p (-c)).transpose,
  by simpa using congrArg Matrix.transpose (columnElimMatrix_mul_neg p (-c)), by simpa using congrArg Matrix.transpose (columnElimMatrix_mul_neg p c)⟩

theorem colOp_apply (p : ι) (c : ι → F) (i k : ι) : (colOp p c).val i k = if i = k then 1 else if k = p then c i else 0 := rfl
theorem rowOp_apply (p : ι) (c : ι → F) (k i : ι) : (rowOp p c).val k i = if i = k then 1 else if k = p then c i else 0 := rfl

theorem colOp_inv_mul (p : ι) (c : ι → F) (x : GL ι F) (i j : ι) :
    ((colOp p c)⁻¹ * x).val i j = x.val i j + if i = p then 0 else -c i * x.val p j := columnElimMatrix_mul_apply p (-c) _ i j
theorem mul_rowOp_inv (p : ι) (c : ι → F) (x : GL ι F) (i j : ι) :
    (x * (rowOp p c)⁻¹).val i j = x.val i j + if j = p then 0 else -c j * x.val i p := by
  refine Eq.trans ?_ (columnElimMatrix_mul_apply p (-c) x.val.transpose j i)
  rw [Units.val_mul, Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

def IsPivotColumn (x : Matrix ι ι F) (j : ι) : Prop := ∃ i, x i j ≠ 0 ∧ (∀ k, k ≠ i → x k j = 0) ∧ ∀ k, k ≠ j → x i k = 0

theorem mem_monomials_of_forall_piv (g : GL ι F) (h : ∀ j, IsPivotColumn g.val j) : g ∈ monomials ι F := by
  choose p h1 h2 h3 using h
  have inj : Function.Injective p := fun j k e => by
    by_contra ne
    exact h1 j (by rw [e]; exact h3 _ _ ne)
  obtain ⟨w, rfl⟩ : ∃ w : Equiv.Perm ι, p = w := ⟨Equiv.ofBijective p inj.bijective_of_finite, rfl⟩
  refine ⟨fun i => Units.mk0 _ (h1 (w.symm i)), w, ?_⟩
  ext i j
  rw [mono_apply]
  split_ifs with e
  · simp [e]
  · exact h2 _ _ e

theorem eliminate (A B : Submonoid (GL ι F)) (H : ∀ (x : ι → ι → F) i j, x i j ≠ 0 → ∃ p q, x p q ≠ 0 ∧
    colOp p (fun i => x i q / x p q) ∈ A ∧ rowOp q (fun j => x p j / x p q) ∈ B) (g : GL ι F) :
    ∃ a ∈ A, ∃ m ∈ monomials ι F, ∃ b ∈ B, g = a * m * b := by
  obtain ⟨s, hs⟩ : ∃ s : Finset ι, ∀ j ∉ s, IsPivotColumn g.val j := ⟨.univ, by simp⟩
  induction s using Finset.strongInduction generalizing g with | _ s ih => ?_
  rcases s.eq_empty_or_nonempty with rfl | ⟨j1, hj1⟩
  · exact ⟨1, one_mem _, g, mem_monomials_of_forall_piv g (by simpa using hs), 1, one_mem _, by simp⟩
  obtain ⟨i1, hi1⟩ : ∃ i, g.val i j1 ≠ 0 := by
    by_contra! h; exact g.det_ne_zero (Matrix.det_eq_zero_of_column_eq_zero j1 h)
  obtain ⟨p, q, h0, hA, hB⟩ := H (fun i j => if j ∈ s then g.val i j else 0) i1 j1 (by simpa [hj1])
  obtain ⟨hq, h0⟩ := ite_ne_right_iff.1 h0
  have hz : ∀ j ∉ s, g.val p j = 0 := fun j hj => by
    obtain ⟨i, -, h2, h3⟩ := hs j hj
    exact h2 p fun e => h0 (e ▸ h3 q fun e => hj (e ▸ hq))
  have e : ∀ j, (if j ∈ s then g.val p j else 0) = g.val p j := fun j => ite_eq_left_iff.2 fun h => (hz j h).symm
  simp only [e, if_pos hq] at hA hB
  obtain ⟨y, ey⟩ : ∃ y, y = (colOp p fun i => g.val i q / g.val p q)⁻¹ * g * (rowOp q fun j => g.val p j / g.val p q)⁻¹ := ⟨_, rfl⟩
  have hy : ∀ i j, y.val i j = if i = p ∧ j = q then g.val p q else g.val i j - g.val i q * g.val p j / g.val p q := by
    intro i j
    rw [ey, mul_rowOp_inv, colOp_inv_mul, colOp_inv_mul]
    by_cases a : i = p <;> by_cases b : j = q <;> simp [a, b, h0]
    ring
  obtain ⟨a, ha, m, hm, b, hb, f⟩ := ih _ (Finset.erase_ssubset hq) y fun j hj => by
    by_cases c : j = q
    · rw [c]; exact ⟨p, by simp [hy, h0], fun k hk => by simp [hy, hk, h0], fun k hk => by simp [hy, hk, h0]⟩
    have hj : j ∉ s := by simpa [c] using hj
    obtain ⟨i, h1, h2, h3⟩ := hs j hj
    have hi : i ≠ p := fun e => h1 (e ▸ hz j hj)
    exact ⟨i, by simp [hy, c, hz j hj, h1], fun k hk => by simp [hy, c, hz j hj, h2 k hk],
      fun k hk => by simp [hy, hi, h3 k hk, h3 q (Ne.symm c)]⟩
  refine ⟨_, mul_mem hA ha, m, hm, _, mul_mem hb hB, ?_⟩
  rw [ey, mul_inv_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul] at f
  simpa only [mul_assoc] using f

variable [LinearOrder ι]

variable (ι F) in
def unipotentSubmonoid : Submonoid (GL ι F) where
  carrier := unip ι F
  one_mem' := ⟨fun _ _ h => Matrix.one_apply_ne h.ne', fun _ => Matrix.one_apply_eq _⟩
  mul_mem' {a b} ha hb := by
    refine ⟨fun i j h => Matrix.BlockTriangular.mul (b := id) (fun i j => ha.1 i j) (fun i j => hb.1 i j) h, fun i => ?_⟩
    rw [Units.val_mul, Matrix.mul_apply, Fintype.sum_eq_single i, ha.2, hb.2, one_mul]
    intro k hk
    rcases hk.lt_or_gt with c | c
    · rw [ha.1 _ _ c, zero_mul]
    · rw [hb.1 _ _ c, mul_zero]

theorem colOp_mem {p : ι} {c : ι → F} (h1 : ∀ i, ‖c i‖ ≤ 1) (h2 : ∀ i, p < i → ‖c i‖ < 1) : colOp p c ∈ iwahoriSubgroupWithDiagonal ι U := by
  refine Subgroup.subset_closure ⟨fun i j => ?_, fun i j h => ?_, fun i => ⟨1, one_mem _, ?_⟩⟩ <;> rw [colOp_apply] <;>
    split_ifs <;> simp_all
theorem rowOp_mem {p : ι} {c : ι → F} (h1 : ∀ i, ‖c i‖ ≤ 1) (h2 : ∀ i, i < p → ‖c i‖ < 1) : rowOp p c ∈ iwahoriSubgroupWithDiagonal ι U := by
  refine Subgroup.subset_closure ⟨fun i j => ?_, fun i j h => ?_, fun i => ⟨1, one_mem _, ?_⟩⟩ <;> rw [rowOp_apply] <;>
    split_ifs <;> simp_all
theorem rowOp_unip {p : ι} {c : ι → F} (h2 : ∀ i, i < p → c i = 0) : rowOp p c ∈ unip ι F := by
  refine ⟨fun i j h => ?_, fun i => ?_⟩ <;> rw [rowOp_apply] <;> split_ifs <;> simp_all

theorem exists_last_max {α : Type} [Finite α] [Nonempty α] [LinearOrder α] (f : α → ℝ) :
    ∃ p, (∀ i, f i ≤ f p) ∧ ∀ i, p < i → f i < f p := by
  obtain ⟨p, h⟩ := Finite.exists_max fun i => toLex (f i, i)
  simp only [Prod.Lex.toLex_le_toLex] at h
  exact ⟨p, fun i => (h i).elim le_of_lt fun h => h.1.le, fun i c => (h i).resolve_right fun h => h.2.not_gt c⟩

theorem div_le {x y : F} (h : ‖x‖ ≤ ‖y‖) : ‖x / y‖ ≤ 1 := by
  rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
theorem div_lt {x y : F} (h : ‖x‖ < ‖y‖) : ‖x / y‖ < 1 := by
  rwa [norm_div, div_lt_one ((norm_nonneg _).trans_lt h)]

theorem bruhat' (g : GL ι F) : ∃ a ∈ iwahoriSubgroupWithDiagonal ι U, ∃ m ∈ monomials ι F, ∃ b ∈ iwahoriSubgroupWithDiagonal ι U, g = a * m * b := by
  refine eliminate (iwahoriSubgroupWithDiagonal ι U).toSubmonoid (iwahoriSubgroupWithDiagonal ι U).toSubmonoid (fun x i j h => ?_) g
  have : Nonempty ι := ⟨i⟩
  choose p p1 p2 using fun j => exists_last_max fun i => ‖x i j‖
  obtain ⟨q, q1, q2⟩ : ∃ q, (∀ j, ‖x (p j) j‖ ≤ ‖x (p q) q‖) ∧ ∀ j, j < q → ‖x (p j) j‖ < ‖x (p q) q‖ :=
    exists_last_max (α := ιᵒᵈ) fun j => ‖x (p (OrderDual.ofDual j)) (OrderDual.ofDual j)‖
  exact ⟨p q, q, norm_pos_iff.1 ((norm_pos_iff.2 h).trans_le ((p1 j i).trans (q1 j))),
    colOp_mem (fun i => div_le (p1 q i)) (fun i c => div_lt (p2 q i c)),
    rowOp_mem (fun j => div_le ((p1 j _).trans (q1 j))) fun j c => div_lt ((p1 j _).trans_lt (q2 j c))⟩

theorem iwasawa' (g : GL ι F) : ∃ a ∈ iwahoriSubgroupWithDiagonal ι U, ∃ m ∈ monomials ι F, ∃ n ∈ unip ι F, g = a * m * n := by
  refine eliminate (iwahoriSubgroupWithDiagonal ι U).toSubmonoid (unipotentSubmonoid ι F) (fun x i j h => ?_) g
  have : Nonempty ι := ⟨i⟩
  obtain ⟨q, ⟨k, hk⟩, hq⟩ := wellFounded_lt.has_min {j | ∃ i, x i j ≠ 0} ⟨j, i, h⟩
  obtain ⟨p, p1, p2⟩ := exists_last_max fun i => ‖x i q‖
  exact ⟨p, q, norm_pos_iff.1 ((norm_pos_iff.2 hk).trans_le (p1 k)),
    colOp_mem (fun i => div_le (p1 i)) (fun i c => div_lt (p2 i c)),
    rowOp_unip fun j c => div_eq_zero_iff.2 (.inl (by_contra fun e => hq j ⟨p, e⟩ c))⟩
end ArtinAllFields.Loc.IwahoriGroup₂
