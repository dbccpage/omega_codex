import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Red
open SymplecticTransfer AdelicSymplecticBasics
variable {H κ : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
  [Fintype κ] [DecidableEq κ] (μ : Measure H) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
  {ρ : H →* Matrix κ κ ℝ} {wt : κ → ℤ}
theorem fd_le {Γ : Subgroup H} [Countable Γ] {D S : Set H} (h : IsFundamentalDomain Γ D μ)
    (hS : ∀ g, ∃ γ ∈ Γ, γ * g ∈ S) : μ D ≤ μ S := by
  rw [h.measure_eq_tsum S]
  refine le_trans (measure_mono fun g hg => ?_) (measure_iUnion_le _)
  obtain ⟨γ, h1, h2⟩ := hS g
  exact mem_iUnion.2 ⟨⟨γ, h1⟩⁻¹, ⟨_, h2, by simp [Subgroup.smul_def]⟩, hg⟩
theorem rad_inv {u : H} (h : Rad wt (ρ u)) : Rad wt (ρ u⁻¹) := h.inv (by rw [← map_mul, inv_mul_cancel, map_one])
theorem uniq {u u' y y' : H} (hu : Rad wt (ρ u)) (hu' : Rad wt (ρ u')) (hy : (ρ y * (ρ y)ᵀ).IsDiag)
    (hy' : (ρ y' * (ρ y')ᵀ).IsDiag) (e : u * y = u' * y') : ρ u = ρ u' := by
  have m1 : Rad wt (ρ (u'⁻¹ * u)) := by rw [map_mul]; exact (rad_inv hu').mul hu
  have m2 := rad_inv m1
  set m := u'⁻¹ * u with hm
  have e1 : ρ y' = ρ m * ρ y := by rw [← map_mul, hm, mul_assoc, e, inv_mul_cancel_left]
  have e2 : ρ m * (ρ y * (ρ y)ᵀ) = (ρ y' * (ρ y')ᵀ) * (ρ m⁻¹)ᵀ := by
    rw [Matrix.mul_assoc, ← transpose_mul, e1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul ρ m⁻¹, inv_mul_cancel,
      map_one, Matrix.one_mul]
  have d0 : ∀ b, (ρ y * (ρ y)ᵀ) b b ≠ 0 := fun b h => by
    have a : (ρ y).det ≠ 0 := left_ne_zero_of_mul_eq_one (b := (ρ y⁻¹).det)
      (by rw [← det_mul, ← map_mul, mul_inv_cancel, map_one, det_one])
    have : (ρ y * (ρ y)ᵀ).det = 0 := by
      rw [← hy.diagonal_diag, det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ b) h
    rw [det_mul, det_transpose] at this
    exact mul_ne_zero a a this
  have : ρ m = 1 := by
    ext a b
    rcases le_or_gt (wt a) (wt b) with h | h
    · exact m1 a b h
    have ne : a ≠ b := fun e => by simp [e] at h
    have := congrFun (congrFun e2 a) b
    rw [← hy.diagonal_diag, ← hy'.diagonal_diag, mul_diagonal, diagonal_mul, transpose_apply, m2 b a h.le,
      one_apply_ne ne.symm, mul_zero] at this
    rw [one_apply_ne ne]
    exact (mul_eq_zero.1 this).resolve_right (d0 b)
  rw [← mul_inv_cancel_left u' u, ← hm, map_mul, this, mul_one]
theorem pack (hρ : Continuous ρ) {Q Y : Set H} (hQ : IsCompact Q) (hY : IsCompact Y) (q : ∀ u ∈ Q, Rad wt (ρ u))
    (y : ∀ y ∈ Y, (ρ y * (ρ y)ᵀ).IsDiag) {x : ℝ → H} (hx : Continuous x) (x1 : ∀ s, Rad wt (ρ (x s))) {a b : κ}
    (x2 : ∀ s (M : Matrix κ κ ℝ), Rad wt M → (ρ (x s) * M) a b = s + M a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, μ ({u ∈ Q | |ρ u a b| ≤ ε} * Y) ≤ ENNReal.ofReal (C * ε) := by
  have hZ := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hx).mul (hQ.mul hY)).measure_lt_top (μ := μ)
  set Z := x '' Icc 0 1 * (Q * Y)
  refine ⟨3 * (μ Z).toReal, by positivity, fun ε ε0 => ?_⟩
  have hS : IsCompact ({u ∈ Q | |ρ u a b| ≤ ε} * Y) :=
    (hQ.inter_right (isClosed_le (hρ.matrix_elem a b).abs continuous_const)).mul hY
  set S := {u ∈ Q | |ρ u a b| ≤ ε} * Y
  set M := ⌈1 / (3 * ε)⌉₊
  have h1 : μ (⋃ m ∈ Finset.range M, x (3 * ε * m) • S) = ∑ m ∈ Finset.range M, μ (x (3 * ε * m) • S) := by
    refine measure_biUnion_finset (fun i _ j _ hij => Set.disjoint_left.2 ?_) fun m _ => (hS.smul _).measurableSet
    rintro _ ⟨_, ⟨u, ⟨u1, u2⟩, v, hv, rfl⟩, rfl⟩ ⟨_, ⟨u', ⟨u1', u2'⟩, v', hv', rfl⟩, e⟩
    have := uniq (ρ := ρ) (wt := wt) (u := x (3 * ε * j) * u') (u' := x (3 * ε * i) * u)
      (by rw [map_mul]; exact (x1 _).mul (q _ u1')) (by rw [map_mul]; exact (x1 _).mul (q _ u1)) (y _ hv') (y _ hv)
      (by simpa [mul_assoc] using e)
    have := congrFun (congrFun this a) b
    rw [map_mul, map_mul, x2 _ _ (q _ u1), x2 _ _ (q _ u1')] at this
    obtain ⟨b1, b2⟩ := abs_le.1 u2
    obtain ⟨b3, b4⟩ := abs_le.1 u2'
    rcases lt_or_gt_of_ne hij with o | o
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast o
      nlinarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast o
      nlinarith
  have h2 : μ (⋃ m ∈ Finset.range M, x (3 * ε * m) • S) ≤ μ Z := measure_mono (iUnion₂_subset fun m hm => by
    rintro _ ⟨_, ⟨u, ⟨u1, -⟩, v, hv, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨by positivity, ?_⟩, rfl⟩, _, ⟨u, u1, v, hv, rfl⟩, rfl⟩
    have := Nat.lt_ceil.1 (Finset.mem_range.1 hm)
    rw [lt_div_iff₀ (by positivity)] at this; linarith)
  simp only [h1, measure_smul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have h3 := ENNReal.toReal_mono hZ.ne h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h3
  rw [← ENNReal.ofReal_toReal hS.measure_lt_top.ne]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : 1 / (3 * ε) ≤ M := Nat.le_ceil _
  rw [div_le_iff₀ (by positivity)] at h4
  have := ENNReal.toReal_nonneg (a := μ S)
  nlinarith [mul_le_mul_of_nonneg_left h3 ε0.le, mul_le_mul_of_nonneg_left h4 this]
theorem summable_exp_neg_mul_sum_abs₂ {ι : Type} [Fintype ι] {k : ℝ} (hk : 0 < k) :
    Summable fun z : ι → ℤ => Real.exp (-k * ∑ i, |(z i : ℝ)|) := by
  classical
  have s1 : Summable fun z : ℤ => Real.exp (-k * |(z : ℝ)|) := by
    have := Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hk)
    refine Summable.of_nat_of_neg ?_ ?_ <;> simpa [mul_comm] using this
  refine summable_of_sum_le (c := ∏ _ : ι, ∑' z : ℤ, Real.exp (-k * |(z : ℝ)|)) (fun _ => (Real.exp_pos _).le) fun s => ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (· i))
    (fun z hz => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hz) fun _ _ _ => (Real.exp_pos _).le).trans ?_
  simp only [Finset.mul_sum, Real.exp_sum]
  rw [← Finset.prod_univ_sum (fun i => s.image (· i)) fun _ (z : ℤ) => Real.exp (-k * |(z : ℝ)|)]
  exact Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    fun i _ => s1.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le
theorem vol_fin (hρ : Continuous ρ) {Q Y : Set H} (hQ : IsCompact Q) (hY : IsCompact Y) (q : ∀ u ∈ Q, Rad wt (ρ u))
    (y : ∀ y ∈ Y, (ρ y * (ρ y)ᵀ).IsDiag) {x : ℝ → H} (hx : Continuous x) (x1 : ∀ s, Rad wt (ρ (x s))) {a b : κ}
    (x2 : ∀ s (M : Matrix κ κ ℝ), Rad wt M → (ρ (x s) * M) a b = s + M a b) {ι : Type} [Fintype ι] {A : (ι → ℝ) → H}
    (A1 : Continuous A) (A2 : ∀ s t, A (s + t) = A s * A t) (A3 : ∀ t, (ρ (A t)).IsDiag)
    {Γ : Subgroup H} [Countable Γ] {D : Set H} (h : IsFundamentalDomain Γ D μ) {C k : ℝ} (hk : 0 < k)
    (hS : ∀ g, ∃ γ ∈ Γ, ∃ t, ∃ u ∈ Q, ∃ y ∈ Y, γ * g = A t * u * y ∧ |ρ u a b| ≤ C * Real.exp (-k * ∑ i, |t i|)) :
    μ D < ⊤ := by
  have hB : IsCompact (univ.pi fun _ : ι => Icc (0 : ℝ) 1) := isCompact_univ_pi fun _ => isCompact_Icc
  set B := univ.pi fun _ : ι => Icc (0 : ℝ) 1
  have ent : ∀ f u c d, ρ (A f * u * (A f)⁻¹) c d = ρ (A f) c c * ρ u c d * ρ (A f)⁻¹ d d := fun f u c d => by
    have i1 : ρ (A f) * ρ (A f)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have i2 : (ρ (A f)⁻¹).IsDiag := by
      have : A (-f) = (A f)⁻¹ := by
        have z : A 0 = 1 := by simpa using A2 0 0
        exact eq_inv_of_mul_eq_one_left (by rw [← A2, neg_add_cancel, z])
      exact this ▸ A3 _
    rw [map_mul, map_mul, ← (A3 f).diagonal_diag, ← i2.diagonal_diag, mul_diagonal, diagonal_mul]; simp
  obtain ⟨R, hR⟩ := hB.bddAbove_image (f := fun f => |ρ (A f) a a * ρ (A f)⁻¹ b b|)
    (((hρ.comp A1).matrix_elem a a).mul ((hρ.comp A1.inv).matrix_elem b b)).abs.continuousOn
  obtain ⟨C', C0, hC⟩ := pack μ hρ (wt := wt) ((hB.prod hQ).image (f := fun p => A p.1 * p.2 * (A p.1)⁻¹) (by fun_prop))
    ((hB.image A1).mul hY) (by
      rintro _ ⟨⟨f, u⟩, ⟨-, hu⟩, rfl⟩ c d hcd
      have := ent f 1 c d
      rw [mul_one, mul_inv_cancel, map_one] at this
      rw [ent, q u hu c d hcd, ← this]) (by
      rintro _ ⟨_, ⟨f, -, rfl⟩, v, hv, rfl⟩
      dsimp only
      rw [map_mul, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ρ v), ← (A3 f).diagonal_diag,
        ← (y v hv).diagonal_diag, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
      exact isDiag_diagonal _) hx x1 x2
  set E := (|R| * |C| + 1) * Real.exp (k * Fintype.card ι)
  have E0 : 0 < E := by positivity
  refine (fd_le μ h (S := ⋃ z : ι → ℤ, A (fun i => z i) • ({u ∈ (fun p => A p.1 * p.2 * (A p.1)⁻¹) '' B ×ˢ Q |
    |ρ u a b| ≤ E * Real.exp (-k * ∑ i, |(z i : ℝ)|)} * (A '' B * Y))) fun g => ?_).trans_lt
    ((measure_iUnion_le _).trans_lt ?_)
  · obtain ⟨γ, hγ, t, u, hu, v, hv, e, hb⟩ := hS g
    have fB : (fun i => Int.fract (t i)) ∈ B := fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    refine ⟨γ, hγ, mem_iUnion.2 ⟨fun i => ⌊t i⌋, _, ⟨_, ⟨⟨(_, u), ⟨fB, hu⟩, rfl⟩, ?_⟩, _, ⟨_, ⟨_, fB, rfl⟩, v, hv, rfl⟩, rfl⟩, ?_⟩⟩
    · dsimp only
      rw [ent, mul_right_comm, abs_mul]
      have s : ∑ i, |(⌊t i⌋ : ℝ)| ≤ ∑ i, |t i| + Fintype.card ι := by
        rw [← Finset.card_univ, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => abs_le.2 ⟨?_, ?_⟩ <;> push_cast <;>
          linarith [neg_abs_le (t i), le_abs_self (t i), Int.floor_le (t i), Int.lt_floor_add_one (t i)]
      have s2 : Real.exp (-k * ∑ i, |t i|) ≤ Real.exp (k * Fintype.card ι) * Real.exp (-k * ∑ i, |(⌊t i⌋ : ℝ)|) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
      refine (mul_le_mul ((hR ⟨_, fB, rfl⟩).trans (le_abs_self R)) (hb.trans (mul_le_mul (le_abs_self C) s2
        (Real.exp_pos _).le (abs_nonneg _))) (abs_nonneg _) (abs_nonneg _)).trans ?_
      simp only [E]
      have := mul_pos (Real.exp_pos (k * Fintype.card ι)) (Real.exp_pos (-k * ∑ i, |(⌊t i⌋ : ℝ)|))
      nlinarith
    · have : t = (fun i => (⌊t i⌋ : ℝ)) + fun i => Int.fract (t i) := funext fun i => by simp
      rw [e]; conv_rhs => rw [this, A2]
      simp [mul_assoc]
  · simp only [measure_smul]
    refine (ENNReal.tsum_le_tsum fun z => hC _ (by positivity)).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (((summable_exp_neg_mul_sum_abs₂ hk).mul_left E).mul_left C')]
    exact ENNReal.ofReal_lt_top
end LocalHarmonicAnalysis.Red
