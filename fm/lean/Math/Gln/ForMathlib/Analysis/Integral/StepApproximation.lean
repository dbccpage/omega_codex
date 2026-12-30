import Gln.ForMathlib.Analysis.Integral.LayerCake
later_mathlib

open MeasureTheory Set NNReal Filter Topology Metric

namespace ModP.Profile

noncomputable abbrev onArc (γ : Profile) (s t : ℝ) : Profile :=
  γ.indicator (Ioc s t) measurableSet_Ioc

theorem le_mul_of_superlevelSet {p : Profile → ℝ} (add : ∀ γ δ, p (γ + δ) ≤ p γ + p δ)
    (smul : ∀ (c : ℝ≥0) γ, p (c • γ) = c * p γ) {K : ℝ} (bounded : ∀ δ ≤ 1, p δ ≤ K)
    {γ : Profile} {C : ℕ} (le : ∀ μ, γ μ ≤ C) {x : ℝ}
    (level : ∀ t : ℝ≥0, p (indicator 1 {μ | t < γ μ} (measurableSet_lt measurable_const
      γ.measurable)) ≤ x) : p γ ≤ C * x := by
  have limit : Tendsto (fun N : ℕ => C * x + K / N) atTop (𝓝 (C * x)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat K).const_add _
  refine ge_of_tendsto limit ((eventually_gt_atTop 0).mono fun N pos => ?_)
  let s := ∑ i ∈ .range (C * N), indicator 1 {μ | ((i + 1) / N : ℝ≥0) < γ μ}
    (measurableSet_lt measurable_const γ.measurable)
  have value (μ) : s μ = ⌈N * γ μ⌉₊ - 1 := by
    set y := ⌈N * γ μ⌉₊
    have few : y ≤ C * N := Nat.ceil_le.2 (by grw [le, Nat.cast_mul, mul_comm])
    have count : {i ∈ Finset.range (C * N) | i + 1 < y} = .range (y - 1) := by grind
    simpa [s, y, indicator_apply, div_lt_iff₀', pos, Nat.lt_ceil] using
      congr((Finset.card $count : ℝ≥0))
  let r := (N : ℝ≥0) • γ - s
  have split : (N : ℝ≥0) • γ = s + r := ext fun μ => .symm <| add_tsub_cancel_of_le <| by
    show s μ ≤ N * γ μ
    simpa [value] using (Nat.ceil_lt_add_one (a := N * γ μ) zero_le).le
  have rest : r ≤ 1 := fun μ => by
    simpa [r, value] using (Nat.le_ceil _).trans le_add_tsub
  have zero : p 0 ≤ 0 := by simpa using (smul 0 0).le
  have scaled := calc N * p γ
    _ ≤ p s + p r := by grw [← add, ← split, smul, NNReal.coe_natCast]
    _ ≤ N * (C * x + K / N) := by
        grw [bounded r rest, Finset.le_sum_of_subadditive p zero add, level]
        simp [field]
  exact le_of_mul_le_mul_left scaled (mod_cast pos)

theorem induction_on_Ioc {P : Profile → Prop} (add : ∀ γ δ, P γ → P δ → P (γ + δ))
    (smul : ∀ (c : ℝ≥0) γ, P γ → P (c • γ)) (interval : ∀ s t, P (onArc 1 s t))
    {γ : Profile} {C : ℝ≥0} (le : γ ≤ const C)
    (limit : ∀ δ : ℕ → Profile, (∀ n, P (δ n)) → (∀ n, δ n ≤ const C) →
      (∀ᵐ μ, Tendsto (δ · μ) atTop (𝓝 (γ μ))) → P γ) : P γ := by
  replace le (μ) : γ μ ≤ C := le μ
  let r (n : ℕ) : ℝ := 1 / (n + 1)
  have pos (n) : 0 < r n := Nat.one_div_pos_of_nat
  let mean (n) (z : ℤ) := min C (⨍ x in closedBall (z * r n) (r n), (γ x : ℝ)).toNNReal
  let cells (n : ℕ) := Finset.Icc (-(n * (n + 1) : ℤ)) (n * (n + 1))
  let δ (n) := ∑ z ∈ cells n, mean n z • onArc 1 ((z - 1) * r n) (z * r n)
  have cell {n μ} (z : ℤ) : μ ∈ Ioc ((z - 1) * r n) (z * r n) ↔ ⌈μ / r n⌉ = z := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ (pos n), div_le_iff₀ (pos n), mem_Ioc]
  have value (n μ) : δ n μ = if ⌈μ / r n⌉ ∈ cells n then mean n ⌈μ / r n⌉ else 0 := by
    simp [δ, indicator_apply, cell, -mem_Ioc]
  have zero : P 0 := by simpa using smul 0 _ (interval 0 0)
  have steps (n) : P (δ n) := Finset.sum_induction _ P add zero fun z _ => smul _ _ (interval ..)
  refine limit δ steps (fun n => le_def.2 fun μ => by simp [value, apply_ite (· ≤ C), mean]) ?_
  have integrable : LocallyIntegrable (γ · : ℝ → ℝ) :=
    (memLp_top_of_bound (by fun_prop) C (.of_forall (by simpa))).locallyIntegrable le_top
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume integrable 1] with μ lebesgue
  have fine : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall pos⟩
  have near (n) : μ ∈ closedBall (⌈μ / r n⌉ * r n) (1 * r n) := by
    grind [Real.closedBall_eq_Icc, (cell ⌈μ / r n⌉).2 rfl]
  have means : Tendsto (fun n => mean n ⌈μ / r n⌉) atTop (𝓝 (γ μ)) := by
    simpa [le] using tendsto_const_nhds (x := C).min
      (tendsto_real_toNNReal (lebesgue _ r fine (.of_forall near)))
  refine means.congr' ((eventually_ge_atTop ⌈|μ|⌉₊).mono fun n large => ?_)
  obtain ⟨lower, upper⟩ : -(n : ℝ) ≤ μ ∧ μ ≤ n := abs_le.1 (Nat.ceil_le.1 large)
  have mem : ⌈μ / r n⌉ ∈ cells n := by
    simp only [cells, r, Finset.mem_Icc, Int.ceil_le, div_div_eq_mul_div, div_one]
    refine ⟨Int.le_ceil_iff.2 ?_, ?_⟩ <;> push_cast <;> nlinarith
  simp [value, mem]

end ModP.Profile
