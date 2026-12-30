import Gln.ArtinConjecture.AllFields.IwahoriLevel.Defs
import Gln.ForMathlib.Compatibility.Lemmas
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Loc.IwahoriGroup₂
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [NormedField F] {U : Subgroup Fˣ}

theorem mem_units {u : Fˣ} : u ∈ units F ↔ ‖(u : F)‖ = 1 := Iff.rfl

theorem mul_le {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
theorem mul_lt {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right hx (norm_nonneg _) hy
theorem mul_lt' {x y : F} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ < 1 := by
  rw [mul_comm]; exact mul_lt hy hx
theorem prod_le {f : ι → F} (h : ∀ i, ‖f i‖ ≤ 1) (s : Finset ι) : ‖∏ i ∈ s, f i‖ ≤ 1 := by
  rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => h i
theorem prod_lt {f : ι → F} (h : ∀ i, ‖f i‖ ≤ 1) (i : ι) (hi : ‖f i‖ < 1) : ‖∏ i, f i‖ < 1 := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; exact mul_lt' hi (prod_le h _)

theorem norm_eq_one_of_mem_tame (hU : IsTame U) {x : F} (h : ∃ u ∈ U, x = u) : ‖x‖ = 1 := by
  obtain ⟨u, hu, rfl⟩ := h; exact hU.norm_eq u hu

theorem mem_tame_of_norm_sub_lt_one (hU : IsTame U) {x y : F} (h : ∃ u ∈ U, x = u) (hy : ‖y - x‖ < 1) : ∃ u ∈ U, y = u := by
  obtain ⟨u, hu, rfl⟩ := h
  have h0 : y ≠ 0 := by rintro rfl; simp [hU.norm_eq u hu] at hy
  refine ⟨Units.mk0 y h0 / u * u, mul_mem (hU.mem _ ?_) hu, by simp⟩
  rwa [Units.val_div_eq_div_val, div_sub_one u.ne_zero, norm_div, hU.norm_eq u hu, div_one]

variable [IsUltrametricDist F]

theorem add_le {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
theorem add_lt {x y : F} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
theorem sum_le {α : Type} {s : Finset α} {f : α → F} (h : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∑ i ∈ s, f i‖ ≤ 1 :=
  Finset.sum_induction f (‖·‖ ≤ 1) (fun _ _ => add_le) (by simp) h
theorem sum_lt {α : Type} {s : Finset α} {f : α → F} (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 :=
  Finset.sum_induction f (‖·‖ < 1) (fun _ _ => add_lt) (by simp) h

variable (F) in
def order {α : Type} [LinearOrder α] (f : ι → α) : Subring (Matrix ι ι F) where
  carrier := {A | (∀ i j, ‖A i j‖ ≤ 1) ∧ ∀ i j, f j < f i → ‖A i j‖ < 1}
  one_mem' := ⟨fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp, fun i j h => by
    rw [Matrix.one_apply_ne (ne_of_apply_ne f h.ne')]; simp⟩
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' a b := ⟨fun i j => add_le (a.1 i j) (b.1 i j), fun i j h => add_lt (a.2 i j h) (b.2 i j h)⟩
  mul_mem' a b := ⟨fun i j => sum_le fun k _ => mul_le (a.1 i k) (b.1 k j), fun i j h => sum_lt fun k _ => by
    rcases lt_or_ge (f k) (f i) with c | c
    · exact mul_lt' (a.2 i k c) (b.1 k j)
    · exact mul_lt (a.1 i k) (b.2 k j (h.trans_le c))⟩

theorem mem_order_const {A : Matrix ι ι F} : A ∈ order F (fun _ : ι => (0 : ℕ)) ↔ ∀ i j, ‖A i j‖ ≤ 1 :=
  ⟨fun h => h.1, fun h => ⟨h, by simp⟩⟩

theorem smul_mem_order {α : Type} [LinearOrder α] {f : ι → α} {A : Matrix ι ι F} (h : A ∈ order F f) {c : F} (hc : ‖c‖ ≤ 1) :
    c • A ∈ order F f := ⟨fun i j => mul_le hc (h.1 i j), fun i j e => mul_lt hc (h.2 i j e)⟩

theorem maxCompact_eq : maxCompact ι F = (order F (fun _ : ι => (0 : ℕ))).toSubmonoid.units :=
  le_antisymm ((Subgroup.closure_le _).2 fun _ h => ⟨mem_order_const.2 fun i j => (h i j).1, mem_order_const.2 fun i j => (h i j).2⟩)
    fun _ h => Subgroup.subset_closure fun i j => ⟨h.1.1 i j, h.2.1 i j⟩

theorem mem_maxCompact' {g : GL ι F} : g ∈ maxCompact ι F ↔ ∀ i j, ‖g.val i j‖ ≤ 1 ∧ ‖g⁻¹.val i j‖ ≤ 1 :=
  ⟨by rw [maxCompact_eq]; exact fun h i j => ⟨h.1.1 i j, h.2.1 i j⟩, fun h => Subgroup.subset_closure h⟩

theorem det_le {A : Matrix ι ι F} (h : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  exact sum_le fun σ _ => by rw [norm_units_zsmul]; exact prod_le (fun i => h _ _) _

theorem mem_maxCompact_iff_det {g : GL ι F} : g ∈ maxCompact ι F ↔ (∀ i j, ‖g.val i j‖ ≤ 1) ∧ ‖g.val.det‖ = 1 := by
  rw [mem_maxCompact']
  refine ⟨fun h => ⟨fun i j => (h i j).1, (det_le fun i j => (h i j).1).eq_of_not_lt fun c => ?_⟩, fun h i j => ⟨h.1 i j, ?_⟩⟩
  · have := mul_lt' c (det_le fun i j => (h i j).2)
    rw [← Matrix.det_mul, g.mul_inv] at this
    simp at this
  · rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply]
    refine mul_le (by simp [h.2]) (det_le fun k l => ?_)
    rw [Matrix.updateRow_apply, Pi.single_apply]
    split_ifs <;> simp [h.1]

theorem isCompact_maxCompact' [ProperSpace F] : IsCompact (maxCompact ι F : Set (GL ι F)) := by
  rw [maxCompact_eq]
  refine Submonoid.units_isCompact ?_
  have : ((order F (fun _ : ι => (0 : ℕ))).toSubmonoid : Set (Matrix ι ι F)) = (Metric.closedBall (0 : F) 1).matrix :=
    Set.ext fun A => mem_order_const.trans (by simp [Set.mem_matrix])
  rw [this]; exact (isCompact_closedBall _ _).matrix

variable [LinearOrder ι]

theorem exists_lt_perm {σ : Equiv.Perm ι} (h : σ ≠ 1) : ∃ i, i < σ i := by
  obtain ⟨i, hi, hm⟩ := σ.support.exists_min_image id (by simpa [Finset.nonempty_iff_ne_empty] using h)
  exact ⟨i, lt_of_le_of_ne (hm _ (Equiv.Perm.apply_mem_support.2 hi)) (Equiv.Perm.mem_support.1 hi).symm⟩

theorem term_lt {A : Matrix ι ι F} (hA : A ∈ order F id) {σ : Equiv.Perm ι} (h : σ ≠ 1) : ‖∏ i, A (σ i) i‖ < 1 := by
  obtain ⟨i, hi⟩ := exists_lt_perm h
  exact prod_lt (fun _ => hA.1 _ _) i (hA.2 _ _ hi)

theorem det_near {A : Matrix ι ι F} (hA : A ∈ order F id) : ‖A.det - ∏ i, A i i‖ < 1 := by
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
  simp only [map_one, one_smul, Equiv.Perm.one_apply, add_sub_cancel_left]
  exact sum_lt fun σ h => by rw [norm_units_zsmul]; exact term_lt hA (Finset.ne_of_mem_erase h)

theorem mem_maxCompact_iff_diag {g : GL ι F} (hg : g.val ∈ order F id) : g ∈ maxCompact ι F ↔ ∀ i, ‖g.val i i‖ = 1 := by
  rw [mem_maxCompact_iff_det]
  have d := det_near hg
  refine ⟨fun h i => (hg.1 i i).eq_of_not_lt fun c => ?_, fun h => ⟨hg.1, (det_le hg.1).eq_of_not_lt fun c => ?_⟩⟩
  · simpa [h.2] using add_lt d (prod_lt (fun i => hg.1 i i) i c)
  · rw [norm_sub_rev] at d
    simpa [h] using add_lt d c

theorem mul_near {A B : Matrix ι ι F} (hB : B ∈ order F id) {i j : ι} (h1 : ∀ k, ‖A i k‖ ≤ 1) (h2 : ∀ k, k < j → ‖A i k‖ < 1) :
    ‖(A * B) i j - A i j * B j j‖ < 1 := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_left]
  refine sum_lt fun k hk => ?_
  rcases (Finset.ne_of_mem_erase hk).lt_or_gt with c | c
  · exact mul_lt' (h2 k c) (hB.1 _ _)
  · exact mul_lt (h1 k) (hB.2 _ _ c)

theorem mul_diag_near {A B : Matrix ι ι F} (hA : A ∈ order F id) (hB : B ∈ order F id) (i : ι) :
    ‖(A * B) i i - A i i * B i i‖ < 1 := mul_near hB (hA.1 i) (hA.2 i)

theorem mem_iw' (hU : IsTame U) {g : GL ι F} : g ∈ iwahoriSubgroupWithDiagonal ι U ↔ g.val ∈ order F id ∧ ∀ i, ∃ u ∈ U, g.val i i = u := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure ⟨h.1.1, h.1.2, h.2⟩⟩
  induction h using Subgroup.closure_induction with
  | mem g h => exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  | one => exact ⟨one_mem _, fun i => ⟨1, one_mem _, by simp⟩⟩
  | mul a b _ _ ha hb =>
    refine ⟨mul_mem ha.1 hb.1, fun i => mem_tame_of_norm_sub_lt_one hU ?_ (mul_diag_near ha.1 hb.1 i)⟩
    obtain ⟨u, hu, e⟩ := ha.2 i
    obtain ⟨v, hv, f⟩ := hb.2 i
    exact ⟨u * v, mul_mem hu hv, by rw [e, f]; rfl⟩
  | inv g _ h =>
    have hn := fun i => norm_eq_one_of_mem_tame hU (h.2 i)
    have h1 := fun i j => (mem_maxCompact'.1 ((mem_maxCompact_iff_diag h.1).2 hn) i j).2
    have h2 : ∀ i j, j < i → ‖g⁻¹.val i j‖ < 1 := by
      intro i j
      induction j using WellFoundedLT.induction with | _ j ih => ?_
      intro c
      have := mul_near (j := j) h.1 (h1 i) fun k hk => ih k hk (hk.trans c)
      rwa [g.inv_mul, Matrix.one_apply_ne c.ne', zero_sub, norm_neg, norm_mul, hn, mul_one] at this
    refine ⟨⟨h1, h2⟩, fun i => ?_⟩
    have := mul_diag_near ⟨h1, h2⟩ h.1 i
    rw [g.inv_mul, norm_sub_rev, Matrix.one_apply_eq] at this
    obtain ⟨v, hv, f⟩ := mem_tame_of_norm_sub_lt_one hU ⟨1, one_mem _, rfl⟩ this
    obtain ⟨u, hu, e⟩ := h.2 i
    exact ⟨v / u, div_mem hv hu, by rw [Units.val_div_eq_div_val, ← f, e, mul_div_cancel_right₀ _ u.ne_zero]⟩

theorem norm_diag (hU : IsTame U) {g : GL ι F} (h : g ∈ iwahoriSubgroupWithDiagonal ι U) (i : ι) : ‖g.val i i‖ = 1 :=
  norm_eq_one_of_mem_tame hU (((mem_iw' hU).1 h).2 i)

theorem iwahori_le_maxCompact_of_isTame (hU : IsTame U) : iwahoriSubgroupWithDiagonal ι U ≤ maxCompact ι F := fun _ h =>
  (mem_maxCompact_iff_diag ((mem_iw' hU).1 h).1).2 (norm_diag hU h)

theorem isOpen_iw' (hU : IsTame U) : IsOpen (iwahoriSubgroupWithDiagonal ι U : Set (GL ι F)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have : ∀ᶠ g : GL ι F in nhds 1, ∀ i j, ‖g.val i j - (1 : Matrix ι ι F) i j‖ < 1 := by
    simp only [Filter.eventually_all]
    intro i j
    exact (isOpen_lt ((Units.continuous_val.matrix_elem i j).sub continuous_const).norm continuous_const).mem_nhds (by simp)
  filter_upwards [this] with g h
  have o := (order F (id : ι → ι)).one_mem
  exact (mem_iw' hU).2 ⟨⟨fun i j => by simpa using add_le (h i j).le (o.1 i j),
    fun i j c => by simpa using add_lt (h i j) (o.2 i j c)⟩, fun i => mem_tame_of_norm_sub_lt_one hU ⟨1, one_mem _, by simp⟩ (h i i)⟩

theorem finite_orbit' [ProperSpace F] (hU : IsTame U) {J J' : Subgroup (GL ι F)} (h : J ≤ maxCompact ι F) (h' : iwahoriSubgroupWithDiagonal ι U ≤ J')
    (x : GL ι F ⧸ J') : (MulAction.orbit J x).Finite := by
  have := QuotientGroup.discreteTopology (Subgroup.isOpen_mono h' (isOpen_iw' hU))
  refine ((isCompact_maxCompact' (ι := ι) (F := F)).image (f := fun g => g • x) (by fun_prop)).finite_of_discrete.subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨g, h g.2, rfl⟩
end ArtinAllFields.Loc.IwahoriGroup₂
