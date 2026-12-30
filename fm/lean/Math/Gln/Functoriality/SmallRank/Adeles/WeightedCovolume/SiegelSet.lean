import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.SiegelSetVolume
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.ArchimedeanDiagonalIntegration
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Red
variable {H κ : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
  [Fintype κ] [DecidableEq κ] (μ : Measure H) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
  {ρ : H →* Matrix κ κ ℝ} {wt : κ → ℤ}
theorem lint_cover {Γ : Subgroup H} [Countable Γ] {D : Set H} (h : IsFundamentalDomain Γ D μ) {Z : Type} [Countable Z]
    (S : Z → Set H) (hm : ∀ z, MeasurableSet (S z)) (e : Z → ℝ≥0∞) (f : H → ℝ≥0∞)
    (hS : ∀ g, ∃ γ ∈ Γ, ∃ z, γ * g ∈ S z ∧ f g ≤ e z) :
    ∫⁻ x in D, f x ∂μ ≤ ∑' z, e z * μ (S z) := by
  let w : H → ℝ≥0∞ := fun x => ∑' z, (S z).indicator (fun _ => e z) x
  have wm : Measurable w := Measurable.ennreal_tsum fun z => measurable_const.indicator (hm z)
  have e1 : ∫⁻ x, w x ∂μ = ∑' z, e z * μ (S z) := by
    rw [lintegral_tsum fun z => (measurable_const.indicator (hm z)).aemeasurable]
    refine tsum_congr fun z => ?_
    rw [lintegral_indicator (hm z), setLIntegral_const]
  rw [← e1, h.lintegral_eq_tsum'' w,
    ← lintegral_tsum (μ := μ.restrict D) (f := fun (γ : Γ) x => w (γ • x)) fun γ => (wm.comp (measurable_const_smul γ)).aemeasurable]
  refine lintegral_mono fun g => ?_
  obtain ⟨γ, hγ, z, h1, h2⟩ := hS g
  refine h2.trans (le_trans ?_ (ENNReal.le_tsum (⟨γ, hγ⟩ : Γ)))
  refine le_trans ?_ (ENNReal.le_tsum z)
  have : (⟨γ, hγ⟩ : Γ) • g = γ * g := rfl
  rw [this, indicator_of_mem h1]
theorem lint_fin (hρ : Continuous ρ) {Q Y : Set H} (hQ : IsCompact Q) (hY : IsCompact Y) (q : ∀ u ∈ Q, Rad wt (ρ u))
    (y : ∀ y ∈ Y, (ρ y * (ρ y)ᵀ).IsDiag) {x : ℝ → H} (hx : Continuous x) (x1 : ∀ s, Rad wt (ρ (x s))) {a b : κ}
    (x2 : ∀ s (M : Matrix κ κ ℝ), Rad wt M → (ρ (x s) * M) a b = s + M a b) {ι : Type} [Fintype ι] {A : (ι → ℝ) → H}
    (A1 : Continuous A) (A2 : ∀ s t, A (s + t) = A s * A t) (A3 : ∀ t, (ρ (A t)).IsDiag)
    {Γ : Subgroup H} [Countable Γ] {D : Set H} (h : IsFundamentalDomain Γ D μ) {C k M : ℝ} (hk : 0 < k)
    (f : H → ℝ≥0∞)
    (hS : ∀ g, ∃ γ ∈ Γ, ∃ t, ∃ u ∈ Q, ∃ y ∈ Y, γ * g = A t * u * y ∧ |ρ u a b| ≤ C * Real.exp (-k * ∑ i, |t i|) ∧
      f g ≤ ENNReal.ofReal (M * Real.exp (k / 2 * ∑ i, |t i|))) :
    ∫⁻ x in D, f x ∂μ < ⊤ := by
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
  have hQ' : IsCompact ((fun p : (ι → ℝ) × H => A p.1 * p.2 * (A p.1)⁻¹) '' (B ×ˢ Q)) :=
    (hB.prod hQ).image (f := fun p => A p.1 * p.2 * (A p.1)⁻¹) (by fun_prop)
  have hY' := (hB.image A1).mul hY
  obtain ⟨C', C0, hC⟩ := pack μ hρ (wt := wt) hQ' hY' (by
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
  set M' := (|M| + 1) * Real.exp (k / 2 * Fintype.card ι)
  have M0 : 0 < M' := by positivity
  let T : (ι → ℤ) → Set H := fun z => {u ∈ (fun p : (ι → ℝ) × H => A p.1 * p.2 * (A p.1)⁻¹) '' (B ×ˢ Q) |
    |ρ u a b| ≤ E * Real.exp (-k * ∑ i, |(z i : ℝ)|)} * (A '' B * Y)
  have Tc : ∀ z, IsCompact (T z) := fun z =>
    (hQ'.inter_right (isClosed_le (hρ.matrix_elem a b).abs continuous_const)).mul hY'
  let S : (ι → ℤ) → Set H := fun z => A (fun i => z i) • T z
  have hm : ∀ z, MeasurableSet (S z) := fun z => ((Tc z).smul _).measurableSet
  have key := lint_cover μ h S hm (fun z => ENNReal.ofReal (M' * Real.exp (k / 2 * ∑ i, |(z i : ℝ)|))) f fun g => by
    obtain ⟨γ, hγ, t, u, hu, v, hv, e, hb, hf⟩ := hS g
    have fB : (fun i => Int.fract (t i)) ∈ B := fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have s : ∑ i, |(⌊t i⌋ : ℝ)| ≤ ∑ i, |t i| + Fintype.card ι := by
      rw [← Finset.card_univ, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => abs_le.2 ⟨?_, ?_⟩ <;> push_cast <;>
        linarith [neg_abs_le (t i), le_abs_self (t i), Int.floor_le (t i), Int.lt_floor_add_one (t i)]
    have s' : ∑ i, |t i| ≤ ∑ i, |(⌊t i⌋ : ℝ)| + Fintype.card ι := by
      rw [← Finset.card_univ, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => abs_le.2 ⟨?_, ?_⟩ <;> push_cast <;>
        linarith [neg_abs_le ((⌊t i⌋ : ℝ)), le_abs_self ((⌊t i⌋ : ℝ)), Int.floor_le (t i), Int.lt_floor_add_one (t i)]
    refine ⟨γ, hγ, fun i => ⌊t i⌋, ⟨_, ⟨_, ⟨⟨(_, u), ⟨fB, hu⟩, rfl⟩, ?_⟩, _, ⟨_, ⟨_, fB, rfl⟩, v, hv, rfl⟩, rfl⟩, ?_⟩, ?_⟩
    · dsimp only
      rw [ent, mul_right_comm, abs_mul]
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
    · refine hf.trans (ENNReal.ofReal_le_ofReal ?_)
      have s3 : Real.exp (k / 2 * ∑ i, |t i|) ≤ Real.exp (k / 2 * Fintype.card ι) * Real.exp (k / 2 * ∑ i, |(⌊t i⌋ : ℝ)|) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
      have p1 := Real.exp_pos (k / 2 * ∑ i, |t i|)
      calc M * Real.exp (k / 2 * ∑ i, |t i|) ≤ (|M| + 1) * Real.exp (k / 2 * ∑ i, |t i|) :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self M]) p1.le
        _ ≤ (|M| + 1) * (Real.exp (k / 2 * Fintype.card ι) * Real.exp (k / 2 * ∑ i, |(⌊t i⌋ : ℝ)|)) :=
            mul_le_mul_of_nonneg_left s3 (by positivity)
        _ = _ := by simp only [M']; ring
  refine key.trans_lt ?_
  have b1 : ∀ z : ι → ℤ, ENNReal.ofReal (M' * Real.exp (k / 2 * ∑ i, |(z i : ℝ)|)) * μ (S z) ≤
      ENNReal.ofReal (M' * C' * E * Real.exp (-(k / 2) * ∑ i, |(z i : ℝ)|)) := fun z => by
    simp only [S, measure_smul]
    refine (mul_le_mul_right (hC _ (by positivity)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have : Real.exp (-(k / 2) * ∑ i, |(z i : ℝ)|) = Real.exp (k / 2 * ∑ i, |(z i : ℝ)|) * Real.exp (-k * ∑ i, |(z i : ℝ)|) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  refine (ENNReal.tsum_le_tsum b1).trans_lt ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) ((summable_exp_neg_mul_sum_abs₂ (half_pos hk)).mul_left _)]
  exact ENNReal.ofReal_lt_top
end UnitaryTraceFormula.ArchimedeanDiagonalIntegration
