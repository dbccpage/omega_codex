import Gln.GaussianModel.AllRanks.CuspForms.Whittaker.ColumnExpansion

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Cusp.Bessel
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal Pointwise
variable {E : Type} [Field E] [NumberField E] {n k : ℕ} {l : Fin n} {h u : GA n E → ℝ≥0∞} {Γ : Subgroup (GL (Fin n) E)} {C : Set (GA n E)} {a : Fin n → Idele E} {g : GA n E}

def fold (Γ : Subgroup (GL (Fin n) E)) (h : GA n E → ℝ≥0∞) (g : GA n E) : ℝ≥0∞ := ∑' γ : Γ, h (global γ.1 * g)

variable (Γ) in
theorem exists_cutoff : ∃ h, Measurable h ∧ ∀ g, fold Γ h g = 1 := by
  have : Countable (_ ⧸ Γ) := Quotient.countable
  refine ⟨fun g => ∑' q : _ ⧸ Γ, (region n E).indicator 1 (global q.out * g),
    .tsum fun _ => (measurable_one.indicator measurableSet_region).comp (measurable_const_mul _), fun g => ?_⟩
  have b : Function.Bijective fun p : Γ × (_ ⧸ Γ) => p.2.out * p.1.1 := by
    refine ⟨fun p q e => ?_, fun γ => (QuotientGroup.mk_out_eq_mul Γ γ).elim fun δ e => ⟨(δ⁻¹, γ), by simp [e]⟩⟩
    have : p.2 = q.2 := by simpa using congrArg (QuotientGroup.mk (s := Γ)) e
    exact Prod.ext (by simpa [this] using e) this
  obtain ⟨γ, m, u⟩ := existsUnique_region g
  simp only [fold, ← mul_assoc, ← map_mul]
  refine (ENNReal.tsum_prod.symm.trans ((Equiv.ofBijective _ b).tsum_eq fun γ => (region n E).indicator 1 (global γ * g))).trans ?_
  rw [tsum_eq_single γ fun δ ne => Set.indicator_of_notMem (mt (u δ) ne) _, Set.indicator_of_mem m, Pi.one_apply]

theorem lintegral_fold (m : Measurable h) (m' : Measurable u) : ∫⁻ g, h g * fold Γ u g ∂.haar = ∫⁻ g, u g * fold Γ h g ∂.haar := by
  simp only [fold, ← ENNReal.tsum_mul_left]
  rw [lintegral_tsum fun _ => (m.fun_mul (m'.fun_comp (measurable_const_mul _))).aemeasurable,
    lintegral_tsum fun _ => (m'.fun_mul (m.fun_comp (measurable_const_mul _))).aemeasurable, ← (Equiv.inv Γ).tsum_eq]
  refine tsum_congr fun γ => (lintegral_mul_left_eq_self _ (global γ.1)).symm.trans (lintegral_congr fun g => ?_)
  rw [← mul_assoc, ← map_mul, mul_comm]; simp

theorem lintegral_le_thick {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν] {u : Y → GA n E} (m : Measurable u) (c : MeasurableSet C)
    (m' : Measurable h) {ε} {s : Set (GA n E)} (l : ∀ g ∈ s, ε ≤ ν {y | (u y)⁻¹ * g ∈ C}) :
    (∫⁻ g in s, h g ∂.haar) * ε ≤ ∫⁻ c in C, ∫⁻ y, h (u y * c) ∂ν ∂.haar := by
  have M : Measurable fun p : GA n E × Y => h p.1 * C.indicator 1 ((u p.2)⁻¹ * p.1) :=
    (m'.comp measurable_fst).mul ((measurable_one.indicator c).comp ((continuous_inv.measurable.comp (m.comp measurable_snd)).mul measurable_fst))
  rw [← lintegral_mul_const _ m', lintegral_lintegral_swap (f := fun c y => h (u y * c)) (m'.comp ((m.comp measurable_snd).mul measurable_fst)).aemeasurable]
  refine ((setLIntegral_mono (M.lintegral_prod_right' (ν := ν)) fun g o => ?_).trans (setLIntegral_le_lintegral ..)).trans_eq
    ((lintegral_lintegral_swap (f := fun g y => h g * C.indicator 1 ((u y)⁻¹ * g)) M.aemeasurable).trans (lintegral_congr fun y => ?_))
  · dsimp only
    grw [l g o, ← lintegral_const_mul_le]
    exact (congrArg _ (lintegral_indicator_one (((continuous_inv.measurable.comp m).mul_const g) c))).ge
  · rw [← lintegral_mul_left_eq_self _ (u y), ← lintegral_indicator c]
    refine lintegral_congr fun x => ?_
    rw [inv_mul_cancel_left]
    simp only [Set.indicator, Pi.one_apply, mul_ite, mul_one, mul_zero]

def tube (k : ℕ) (a : Fin n → Idele E) (C : Set (GA n E)) : Set (GA n E) :=
  {g | ∃ y, (y ∈ block n _ k ∧ detNorm y = 1) ∧ ∃ c ∈ C, diagGL a * (y * c) = g}

theorem measurableSet_tube (c : IsCompact C) : MeasurableSet (tube k a C) := by
  convert (((isClosed_block (k := k)).inter (isClosed_eq continuous_detNorm (continuous_const (y := 1)))).mul_right_of_isCompact c).measurableSet.preimage
    (measurable_const_mul (diagGL a)⁻¹)
  ext g
  simp only [Set.mem_preimage, Set.mem_mul, eq_inv_mul_iff_mul_eq]; rfl

theorem mul_mem_tube {x : GA n E} (m : x ∈ block n _ k) (e : detNorm x = 1) : g ∈ tube k a C → x * g ∈ tube k a C := by
  rintro ⟨y, ⟨b, d⟩, c, o, rfl⟩
  refine ⟨(diagGL a)⁻¹ * x * diagGL a * y, ⟨mul_mem (mem_block.2 fun i j l => ?_) b, by simp [e, d]⟩, c, o, by group⟩
  rw [← map_inv, Units.val_mul, Units.val_mul, coe_diagGL, coe_diagGL, mul_diagonal, diagonal_mul, mem_block.1 m i j l]
  split_ifs <;> simp [*]

variable (E) in
def strip (l : Fin n) : Set (Fin n → Adele E) := (Set.Ici l).pi fun _ => domain E

theorem measurableSet_strip : MeasurableSet (strip E l) := .pi (Set.to_countable _) fun _ _ => measurableSet_domain

theorem volume_columns (c : IsCompact C) (l : Fin n) : ∃ B ≠ ⊤, ∀ a g, volume ({x | (column l x)⁻¹ * g ∈ tube l a C} ∩ strip E l) ≤
    .ofReal (detNorm (ratios l a))⁻¹ * B * (tube (l + 1) a C).indicator 1 g := by
  obtain ⟨r, -, sub⟩ := exists_domain_subset E
  have z := isCompact_univ_pi fun i => ((c.mul c.inv).image (Units.continuous_val.matrix_elem i l)).union (isCompact_cube (K := E) (r := r + r))
  refine ⟨_, z.measure_ne_top (μ := volume), fun a g => ?_⟩
  obtain e | ⟨x₀, m₀, s₀⟩ := Set.eq_empty_or_nonempty ({x | (column l x)⁻¹ * g ∈ tube l a C} ∩ strip E l)
  · simp [e]
  obtain ⟨y₀, ⟨b₀, d₀⟩, c₀, o₀, e₀⟩ := m₀
  have := mul_mem_tube (column_mem_block (l := l) x₀) ((congrArg inorm (Units.ext (det_column x₀))).trans (map_one _))
    ⟨y₀, ⟨block_mono l.1.le_succ b₀, d₀⟩, c₀, o₀, e₀⟩
  rw [mul_inv_cancel_left] at this
  rw [Set.indicator_of_mem this, Pi.one_apply, mul_one, show detNorm (ratios l a) = detNorm (y₀⁻¹ * ratios l a) by simp [d₀],
    ← volume_preimage_mulVec _ z.measurableSet, ← measure_preimage_add _ x₀]
  refine measure_mono ?_
  rintro x ⟨⟨y, ⟨b, -⟩, c, o, e⟩, s⟩ i -
  obtain lt | le := lt_or_ge i l
  · have : column l ((y₀⁻¹ * ratios l a).1 *ᵥ x) * (y₀⁻¹ * y) = c₀ * c⁻¹ := by
      rw [column_add, _root_.mul_inv_rev, mul_assoc, ← e₀, eq_inv_mul_iff_mul_eq, ← mul_assoc, column_mul_diagGL, mul_assoc, mul_right_inj] at e
      rw [Units.val_mul, ← mulVec_mulVec, ← mul_assoc, ← block_mul_column (inv_mem b₀), eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, e, inv_mul_cancel_left]
    refine .inl ⟨_, Set.mul_mem_mul o₀ (Set.inv_mem_inv.2 o), ?_⟩
    have k := mem_block.1 (mul_mem (inv_mem b₀) b)
    beta_reduce
    rw [← this, column_mul_apply, k i l (.inr le_rfl), k l l (.inr le_rfl), ite_eq_right lt.ne, ite_eq_left rfl, zero_add, mul_one, cut, ite_eq_left lt]
  · right
    beta_reduce
    rw [block_mulVec (mul_mem (inv_mem b₀) (ratios_mem_block a)) _ le]
    simpa using sub_mem_cube (sub (s i le)) (sub (s₀ i le))

theorem tsum_columns (m : Measurable h) (g) : ∑' p : block n E l × {v : Fin n → E // ∀ i, l ≤ i → v i = 0},
    ∫⁻ x, h ((column l x)⁻¹ * (global ((column l p.2.1)⁻¹ * p.1.1) * g)) ∂cell E _ ≤ ∫⁻ x in strip E l, fold (block n E l) h ((column l x)⁻¹ * g) := by
  unfold fold
  rw [ENNReal.tsum_prod', lintegral_tsum fun _ => (m.fun_comp ((continuous_column.fun_inv.mul_const g).const_mul _).measurable).aemeasurable]
  refine ENNReal.tsum_le_tsum fun γ => ?_
  have b : global γ.1 ∈ block n _ l := map_mem_block _ γ.2
  have : ∫⁻ x in strip E l, h (global γ.1 * ((column l x)⁻¹ * g)) = ∫⁻ x, (strip E l).indicator (fun x => h ((column l x)⁻¹ * (global γ.1 * g))) x := by
    conv_rhs => rw [← one_mul (lintegral ..), ← ENNReal.ofReal_one, ← inv_one, ← detNorm_global γ.1, ← lintegral_mulVec]
    rw [← lintegral_indicator measurableSet_strip]
    generalize global γ.1 = y at b
    refine lintegral_congr fun x => Set.indicator_eq_indicator (forall₂_congr fun i le => by rw [block_mulVec b _ le]) (congrArg h ?_)
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← block_mul_column b, mul_assoc, mul_inv_cancel_left]
  rw [this, ← Constant.tsum_lintegral_cell]
  refine le_trans (ENNReal.tsum_le_tsum fun v => ?_) (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _)
  rw [cell_eq]
  refine setLIntegral_mono' (.univ_pi fun _ => measurableSet_domain) fun x o => le_of_eq ?_
  rw [Set.indicator_of_mem (show rat v.1 + x ∈ strip E l from fun i le => by simpa [v.2 i le] using o i trivial), column_add, map_mul, map_inv, global_column]
  simp only [_root_.mul_inv_rev, mul_assoc]

def energy (k : Fin n) (f : GA n E → ℂ) (g : GA n E) : ℝ≥0∞ := ∫⁻ x, ‖stage k f (column k x * g)‖ₑ ^ 2 ∂cell E (Fin n)

variable {f : GA (n + 1) E → ℂ} {C : Set (GA (n + 1) E)}

theorem fold_stage_le (c : IsCusp f) (k : Fin n) {h : GA (n + 1) E → ℝ≥0∞} {g B}
    (l : ∀ γ ∈ block (n + 1) E (k + 1), ∑' p : block (n + 1) E k × {v : Fin (n + 1) → E // ∀ i, k.castSucc ≤ i → v i = 0},
      h (global ((column k.castSucc p.2.1)⁻¹ * p.1.1) * (global γ * g)) ≤ B) :
    fold (block _ E (k + 1)) (fun g => h g * ‖stage k f g‖ₑ ^ 2) g ≤ B * energy k.succ f g := by
  have w := mirabolic_stage c k.succ
  rw [energy, ← w.tsum_coeff (continuous_stage c _), ← ENNReal.tsum_mul_left, fold,
    ← ENNReal.tsum_fiberwise _ fun γ : block (n + 1) E (k + 1) => Pi.single k.castSucc 1 ᵥ* γ.1.1]
  refine ENNReal.tsum_le_tsum fun ξ => ?_
  generalize e : (_ ⁻¹' {ξ} : Set (block (n + 1) E (k + 1))) = s
  replace e (γ : s) : Pi.single k.castSucc 1 ᵥ* γ.1.1.1 = ξ := e.ge γ.2
  have (γ : s) : stage k f (global γ.1.1 * g) = coeff (stage k.succ f) k.succ ξ g := by
    rw [← e γ, ← w.coeff_global γ.1.2, ← stage_step c.1 rfl]; rfl
  simp only [this, ENNReal.tsum_mul_right]
  obtain _ | ⟨⟨γ₀⟩⟩ := isEmpty_or_nonempty s
  · simp
  choose v z m using fun γ : s => exists_column_mul (l := k.castSucc) (mul_mem γ.1.2 (inv_mem γ₀.1.2))
    (by rw [Units.val_mul, ← vecMul_vecMul, e γ, ← e γ₀, vecMul_vecMul, Units.mul_inv, vecMul_one])
  gcongr
  refine le_trans (le_trans (le_of_eq (tsum_congr fun γ => ?_)) (ENNReal.tsum_comp_le_tsum_of_injective (f := fun γ => (⟨_, m γ⟩, ⟨v γ, z γ⟩))
    (fun γ δ e => ?_) _)) (l γ₀ γ₀.1.2)
  · simp only [inv_mul_cancel_left]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel_right]
  · simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
    exact Subtype.ext (Subtype.ext (by simpa [e.2] using e.1))

theorem lintegral_last (c : IsCompact C) : ∃ B ≠ ⊤, ∀ a h, Measurable h → fold (block _ E n) h ≤ (tube n a C).indicator 1 → ∫⁻ g, h g ∂.haar ≤ B := by
  obtain ⟨V, v, near⟩ := exists_compact_mem_nhds (1 : GA n E)
  obtain ⟨T, sub⟩ := exists_subset_slab_of_isCompact₂ v
  have d := (v.image continuous_up).inv.mul c
  have pos := (Measure.measure_pos_of_mem_nhds .haar near).ne'
  refine ⟨_, ENNReal.div_ne_top (ENNReal.mul_ne_top (vol_slab_lt_top (n := n) (E := E) T).ne (d.measure_ne_top (μ := .haar))) pos, fun a h m l => ?_⟩
  have : h.support ⊆ tube n a C := fun g ne => by_contra fun o => ne (by simpa [o] using (ENNReal.le_tsum 1).trans (l g))
  have s := (isClosed_boundedDeterminantSet₂ (n := n) (E := E) (T := T)).measurableSet
  rw [ENNReal.le_div_iff_mul_le (.inl pos) (.inl v.measure_ne_top), ← setLIntegral_eq_of_support_subset this, ← setLIntegral_const _ (vol n E _)]
  refine (lintegral_le_thick (Measure.haar.restrict (boundedDeterminantSet₂ n E T)) (continuous_up.const_mul (diagGL a)).measurable d.measurableSet m ?_).trans
    (lintegral_mono fun c => ?_)
  · rintro _ ⟨y, ⟨b, e⟩, c, o, rfl⟩
    obtain ⟨y, rfl⟩ := mem_block_last.1 b
    rw [detNorm_apply, det_up, ← detNorm_apply, detNorm_eq_exp, Real.exp_eq_one_iff, neg_eq_zero] at e
    rw [Measure.restrict_apply' s, ← measure_preimage_mul _ y (_ ∩ _)]
    refine measure_mono fun x i => ⟨⟨(up x)⁻¹, Set.inv_mem_inv.2 ⟨x, i, rfl⟩, c, o, ?_⟩, by simpa [mem_boundedDeterminantSet_iff, e] using sub i⟩
    simp only [map_mul]; group
  · obtain ⟨b, z, e⟩ := exists_diagGL_up a
    have : ∫⁻ x in boundedDeterminantSet₂ n E T, h (diagGL a * up x * c) ∂.haar = ∫⁻ x, (boundedDeterminantSet₂ n E T).indicator 1 (x * b⁻¹) * h (up x * (z * c)) ∂.haar := by
      rw [← lintegral_indicator s]
      refine (lintegral_congr fun x => ?_).trans (lintegral_mul_left_eq_self _ b)
      simp [Set.indicator, mem_boundedDeterminantSet_iff, e, mul_assoc]
    have inv (γ) (x : GA n E) : (boundedDeterminantSet₂ n E T).indicator (1 : GA n E → ℝ≥0∞) (global γ * x) = (boundedDeterminantSet₂ n E T).indicator 1 x := by simp [Set.indicator, mem_boundedDeterminantSet_iff]
    rw [this, ← RamanujanBound.Change.lintegral_unfold (((measurable_one.indicator s).fun_comp (measurable_mul_const _)).fun_mul
      (m.fun_comp (continuous_up.mul_const _).measurable)), ← lintegral_indicator_one s, ← lintegral_vol_mul inv b⁻¹]
    refine lintegral_mono fun x => ?_
    simp only [mul_assoc, inv, ENNReal.tsum_mul_left, map_mul, ← map_up]
    exact mul_le_of_le_one_right' (((ENNReal.tsum_comp_le_tsum_of_injective (f := fun γ => (⟨up γ, mem_block_last.2 ⟨γ, rfl⟩⟩ : block _ E n))
      (fun _ _ e => up_injective congr($e.1)) _).trans (l _)).trans (Set.indicator_le_self _ 1 _))

theorem lintegral_energy (cusp : IsCusp f) (c : IsCompact C) (k : Fin (n + 1)) : ∃ B ≠ ⊤, ∀ a h, Measurable h →
    fold (block _ E k) h ≤ (tube k a C).indicator 1 →
      ∫⁻ g, h g * energy k f g ∂.haar ≤ B * ∏ l ∈ .Ico k (.last n), .ofReal (detNorm (ratios l a))⁻¹ := by
  induction k using Fin.reverseInduction with
  | last =>
    obtain ⟨B, ne, b⟩ := lintegral_last c
    obtain ⟨A, small⟩ := cusp.bounded
    have (g : GA (n + 1) E) : energy (.last n) f g ≤ ENNReal.ofReal A ^ 2 := lintegral_le_const (.of_forall fun x => by grw [Fin.val_last, stage_last, ← ofReal_norm, small])
    refine ⟨B * .ofReal A ^ 2, by finiteness, fun a h m l => ?_⟩
    grw [Finset.Ico_self, Finset.prod_empty, mul_one, ← b a h m l, ← lintegral_mul_const _ m]
    gcongr; exact this _
  | cast k ih =>
    obtain ⟨B, ne, b⟩ := ih
    obtain ⟨A, ne', vol⟩ := volume_columns c k.castSucc
    obtain ⟨χ, mχ, one⟩ := exists_cutoff (block (n + 1) E (k + 1))
    refine ⟨A * B, by finiteness, fun a h m l => ?_⟩
    have inv (γ : block (n + 1) E (k + 1)) (g) : (tube (k + 1) a C).indicator (1 : GA (n + 1) E → ℝ≥0∞) (global γ.1 * g) = (tube (k + 1) a C).indicator 1 g :=
      have b : global γ.1 ∈ block _ _ (k + 1) := map_mem_block _ γ.2
      Set.indicator_eq_indicator ⟨fun o => inv_mul_cancel_left (global γ.1) g ▸ mul_mem_tube (inv_mem b) (by simp) o, mul_mem_tube b (by simp)⟩ rfl
    have w := (continuous_stage cusp k).measurable.enorm.pow_const 2
    have col : Measurable fun p : GA (n + 1) E × (Fin (n + 1) → Adele E) => column k.castSucc p.2 := continuous_column.measurable.comp measurable_snd
    have m₁ := m.fun_comp ((continuous_inv.measurable.fun_comp col).fun_mul measurable_fst)
    have swap : ∫⁻ g, h g * energy k.castSucc f g ∂.haar =
        ∫⁻ g, (∫⁻ x, h ((column k.castSucc x)⁻¹ * g) ∂cell E _) * ‖stage k f g‖ₑ ^ 2 * fold (block _ E (k + 1)) χ g ∂.haar := by
      simp only [one, mul_one, energy, Fin.val_castSucc]
      rw [lintegral_congr fun g => (lintegral_const_mul (h g) (w.fun_comp (continuous_column.mul_const g).measurable)).symm,
        lintegral_lintegral_swap ((m.fun_comp measurable_fst).fun_mul (w.fun_comp (col.fun_mul measurable_fst))).aemeasurable]
      simp only [← lintegral_mul_const' _ _ (ENNReal.pow_ne_top enorm_ne_top)]
      rw [lintegral_lintegral_swap (μ := Measure.haar) (m₁.fun_mul (w.fun_comp measurable_fst)).aemeasurable]
      exact lintegral_congr fun x => .trans (by simp only [inv_mul_cancel_left]) (lintegral_mul_left_eq_self _ (column k.castSucc x))
    have next := b a (fun g => χ g * (tube (k + 1) a C).indicator 1 g) (mχ.mul (measurable_one.indicator (measurableSet_tube c))) fun g => by
      simp only [fold, inv, ENNReal.tsum_mul_right]
      exact ((congrArg (· * _) (one g)).trans (one_mul _)).le
    rw [swap, lintegral_fold (m₁.lintegral_prod_right'.fun_mul w) mχ, show Finset.Ico k.castSucc (.last n) = insert k.castSucc (.Ico k.succ (.last n)) by
      ext; simp only [Finset.mem_Ico, Finset.mem_insert]; grind, Finset.prod_insert (by simp), mul_mul_mul_comm]
    grw [← next, ← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono fun g => (mul_le_mul_right (fold_stage_le cusp k fun γ o => (tsum_columns (l := k.castSucc) m _).trans
      (le_trans ?_ ((vol a _).trans_eq (congrArg _ (inv ⟨γ, o⟩ g))))) _).trans_eq (by ring)
    rw [← Measure.restrict_apply' measurableSet_strip]
    exact (lintegral_mono fun x => l _).trans (lintegral_indicator_one_le {x | (column k.castSucc x)⁻¹ * (global γ * g) ∈ tube k a C})

theorem lintegral_square (cusp : IsCusp f) (c : IsCompact C) : ∃ B ≠ ⊤, ∀ a,
    ∫⁻ g in C, ‖whittaker 1 f (diagGL a * g)‖ₑ ^ 2 ∂.haar ≤ B * ∏ l ∈ .Iio (.last n), .ofReal (detNorm (ratios l a))⁻¹ := by
  obtain ⟨B, ne, b⟩ := lintegral_energy cusp c 0
  refine ⟨B, ne, fun a => le_trans ?_ (b a (fun g => C.indicator 1 ((diagGL a)⁻¹ * g))
    ((measurable_one.indicator c.measurableSet).comp (measurable_const_mul _)) fun g => ?_)⟩
  · have (x : _ → Adele E) : column (0 : Fin (n + 1)) x = 1 := Units.ext (Matrix.ext fun i j => by simp [column_apply, Matrix.one_apply])
    rw [← lintegral_indicator c.measurableSet]
    refine (lintegral_mono fun g => ?_).trans_eq (lintegral_mul_left_eq_self _ (diagGL a))
    beta_reduce
    rw [inv_mul_cancel_left]
    simp [energy, this, stage_zero, Set.indicator]
  · rw [fold, tsum_eq_single 1 fun γ ne => (ne (Subtype.ext (Units.ext (Matrix.ext fun i j => mem_block.1 γ.2 i j (by simp))))).elim]
    by_cases o : (diagGL a)⁻¹ * g ∈ C
    · simp [o, show g ∈ tube 0 a C from ⟨1, ⟨one_mem _, map_one _⟩, _, o, by simp⟩]
    · simp [o]

end Grand.Cusp.Bessel
