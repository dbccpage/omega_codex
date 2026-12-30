import Gln.Functoriality.TensorProducts.AnalyticContinuation.EntireFamilies
open MeasureTheory Filter Topology Set Metric
open scoped Real
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z
namespace EntireFamilies
open UnitaryWhittaker.ArchimedeanZetaAssembly (IsEntireGluing)

theorem tail (C X δ : ℝ) (hδ : 0 < δ) : ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t →
    2 * |C| * Real.exp (|C| * t) * Real.exp (X ^ 2 - t ^ 2) ≤ δ := by
  set η := δ / (2 * |C| + 1) with hη
  have hη0 : 0 < η := by positivity
  set L := X ^ 2 + |Real.log η| with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨2 * |C| + 2 + 2 * L, by have := abs_nonneg C; linarith, fun t ht => ?_⟩
  have hC0 := abs_nonneg C
  have ht2 : 2 ≤ t := by linarith
  have hCt : |C| * t ≤ t ^ 2 / 2 := by
    have h1 : |C| ≤ t / 2 := by linarith
    nlinarith
  have hLt : L ≤ t ^ 2 / 2 := by nlinarith
  have he : |C| * t + (X ^ 2 - t ^ 2) ≤ Real.log η := by
    have := neg_abs_le (Real.log η)
    nlinarith
  have hexp : Real.exp (|C| * t) * Real.exp (X ^ 2 - t ^ 2) ≤ η := by
    rw [← Real.exp_add]
    calc _ ≤ Real.exp (Real.log η) := Real.exp_le_exp.2 he
      _ = η := Real.exp_log hη0
  calc 2 * |C| * Real.exp (|C| * t) * Real.exp (X ^ 2 - t ^ 2)
      = 2 * |C| * (Real.exp (|C| * t) * Real.exp (X ^ 2 - t ^ 2)) := by ring
    _ ≤ 2 * |C| * η := by gcongr
    _ ≤ δ := by
      rw [hη, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith

theorem norm_exp_sq₂ (s : ℂ) : ‖Complex.exp (s ^ 2)‖ = Real.exp (s.re ^ 2 - s.im ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [sq, Complex.mul_re]

theorem sq_le_exp (D c t : ℝ) (hD : 0 ≤ D) (hc : 0 < c) : D * t ^ 2 ≤ 2 * D / c ^ 2 * Real.exp (c * |t|) := by
  have h := Real.quadratic_le_exp_of_nonneg (mul_nonneg hc.le (abs_nonneg t))
  have h2 : (c * |t|) ^ 2 / 2 ≤ Real.exp (c * |t|) := by nlinarith [mul_nonneg hc.le (abs_nonneg t)]
  have e : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (c * |t|)]

theorem cexp_le (C t : ℝ) (ht : 0 ≤ t) : C * Real.exp (C * t) ≤ |C| * Real.exp (|C| * t) :=
  mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C) ht)) (Real.exp_pos _).le (abs_nonneg C)

theorem strip {Y : Type} [TopologicalSpace Y] {x X : ℝ} (hXx : x < X) (hX0 : 0 < X) {A B E : Y → ℂ → ℂ}
    (hE : ∀ y, IsEntireGluing x (A y) (B y) (E y)) (hA : ContinuousOn (Function.uncurry A) {p | x < p.2.re})
    (hB : ContinuousOn (Function.uncurry B) {p | p.2.re < -x}) (y₀ : Y) {C : ℝ}
    (hC : ∀ᶠ y in 𝓝 y₀, ∀ s : ℂ, s.re = X → ‖A y s‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖B y (-s)‖ ≤ C * Real.exp (C * |s.im|))
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ y in 𝓝 y₀, ∀ s : ℂ, |s.re| ≤ X → ‖(E y s - E y₀ s) * Complex.exp (s ^ 2)‖ ≤ δ := by
  obtain ⟨T, hT1, hT⟩ := tail C X δ hδ
  have cK1 : IsCompact ((fun t : ℝ => (X : ℂ) + t * Complex.I) '' Icc (-T) T) := isCompact_Icc.image (by fun_prop)
  have cK2 : IsCompact ((fun t : ℝ => (-X : ℂ) + t * Complex.I) '' Icc (-T) T) := isCompact_Icc.image (by fun_prop)
  have oA : IsOpen {p : Y × ℂ | x < p.2.re} := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)
  have oB : IsOpen {p : Y × ℂ | p.2.re < -x} := isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const
  have hδ' : 0 < δ / Real.exp (X ^ 2) := by positivity
  have t1 := tube cK1 y₀ (fun z hz => hA.continuousAt (oA.mem_nhds (by
    obtain ⟨t, -, rfl⟩ := hz
    show x < ((X : ℂ) + t * Complex.I).re
    simp; linarith))) hδ'
  have t2 := tube cK2 y₀ (fun z hz => hB.continuousAt (oB.mem_nhds (by
    obtain ⟨t, -, rfl⟩ := hz
    show ((-X : ℂ) + t * Complex.I).re < -x
    simp; linarith))) hδ'
  have hC0 := hC.self_of_nhds
  filter_upwards [t1, t2, hC] with y h1 h2 h3
  obtain ⟨C1, hC1⟩ := (hE y).2.2 X
  obtain ⟨C2, hC2⟩ := (hE y₀).2.2 X
  have hdf : Differentiable ℂ (fun s => (E y s - E y₀ s) * Complex.exp (s ^ 2)) :=
    ((hE y).1.sub (hE y₀).1).mul (Complex.differentiable_exp.comp (differentiable_id.pow 2))
  have hmem : ∀ (z : ℂ) (w : ℝ), z.re = w → z = (w : ℂ) + z.im * Complex.I := fun z w hw => by
    apply Complex.ext <;> simp [hw]
  have bdE : ∀ w : Y, (∀ s : ℂ, s.re = X → ‖A w s‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖B w (-s)‖ ≤ C * Real.exp (C * |s.im|)) →
      ∀ z : ℂ, |z.re| = X → ‖E w z‖ ≤ |C| * Real.exp (|C| * |z.im|) := fun w hw z hz => by
    refine le_trans ?_ (cexp_le C |z.im| (abs_nonneg _))
    rcases (abs_eq hX0.le).1 hz with h | h
    · rw [((hE w).2.1 z).1 (by rw [h]; exact hXx)]
      exact (hw z h).1
    · rw [((hE w).2.1 z).2 (by rw [h]; linarith)]
      have := (hw (-z) (by simp [h])).2
      simpa using this
  have edge : ∀ z : ℂ, |z.re| = X → ‖(E y z - E y₀ z) * Complex.exp (z ^ 2)‖ ≤ δ := by
    intro z hz
    rw [norm_mul, norm_exp_sq₂]
    have hre2 : z.re ^ 2 = X ^ 2 := by rw [← sq_abs, hz]
    rw [hre2]
    rcases le_or_gt |z.im| T with hT' | hT'
    · have bnd : ‖E y z - E y₀ z‖ < δ / Real.exp (X ^ 2) := by
        rcases (abs_eq hX0.le).1 hz with h | h
        · have hz1 : z ∈ (fun t : ℝ => (X : ℂ) + t * Complex.I) '' Icc (-T) T := ⟨z.im, abs_le.1 hT', (hmem z X h).symm⟩
          rw [((hE y).2.1 z).1 (by rw [h]; exact hXx), ((hE y₀).2.1 z).1 (by rw [h]; exact hXx)]
          exact h1 z hz1
        · have hz1 : z ∈ (fun t : ℝ => (-X : ℂ) + t * Complex.I) '' Icc (-T) T := ⟨z.im, abs_le.1 hT', by
            apply Complex.ext <;> simp [h]⟩
          rw [((hE y).2.1 z).2 (by rw [h]; linarith), ((hE y₀).2.1 z).2 (by rw [h]; linarith)]
          exact h2 z hz1
      have hexp : Real.exp (X ^ 2 - z.im ^ 2) ≤ Real.exp (X ^ 2) := Real.exp_le_exp.2 (by nlinarith [sq_nonneg z.im])
      calc ‖E y z - E y₀ z‖ * Real.exp (X ^ 2 - z.im ^ 2) ≤ δ / Real.exp (X ^ 2) * Real.exp (X ^ 2) := by gcongr
        _ = δ := by field_simp
    · have b1 := bdE y h3 z hz
      have b0 := bdE y₀ hC0 z hz
      have ht := hT |z.im| hT'.le
      rw [sq_abs] at ht
      calc ‖E y z - E y₀ z‖ * Real.exp (X ^ 2 - z.im ^ 2) ≤ (‖E y z‖ + ‖E y₀ z‖) * Real.exp (X ^ 2 - z.im ^ 2) := by
            gcongr; exact norm_sub_le _ _
        _ ≤ (|C| * Real.exp (|C| * |z.im|) + |C| * Real.exp (|C| * |z.im|)) * Real.exp (X ^ 2 - z.im ^ 2) := by gcongr
        _ = 2 * |C| * Real.exp (|C| * |z.im|) * Real.exp (X ^ 2 - z.im ^ 2) := by ring
        _ ≤ δ := ht
  intro s hs
  have hcX : 0 < π / (4 * X) := by positivity
  refine PhragmenLindelof.vertical_strip (a := -X) (b := X) (f := fun s => (E y s - E y₀ s) * Complex.exp (s ^ 2))
    hdf.diffContOnCl ⟨π / (4 * X), ?_, 2 * (|C1| + |C2|) / (π / (4 * X)) ^ 2, ?_⟩
    (fun z hz => edge z (by rw [hz, abs_neg, abs_of_pos hX0])) (fun z hz => edge z (by rw [hz, abs_of_pos hX0]))
    (abs_le.1 hs).1 (abs_le.1 hs).2
  · rw [sub_neg_eq_add, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  · refine Asymptotics.IsBigO.of_bound ((|C1| + |C2|) * Real.exp (X ^ 2)) ?_
    rw [Filter.eventually_inf_principal]
    refine Filter.Eventually.of_forall fun z hz => ?_
    have hzr : |z.re| ≤ X := abs_le.2 ⟨hz.1.le, hz.2.le⟩
    have e1 := hC1 z hzr
    have e0 := hC2 z hzr
    have hD : 0 ≤ |C1| + |C2| := by positivity
    have g1 : C1 * Real.exp (C1 * z.im ^ 2) ≤ |C1| * Real.exp ((|C1| + |C2|) * z.im ^ 2) :=
      (cexp_le C1 (z.im ^ 2) (sq_nonneg _)).trans (by gcongr; linarith [abs_nonneg C2])
    have g0 : C2 * Real.exp (C2 * z.im ^ 2) ≤ |C2| * Real.exp ((|C1| + |C2|) * z.im ^ 2) :=
      (cexp_le C2 (z.im ^ 2) (sq_nonneg _)).trans (by gcongr; linarith [abs_nonneg C1])
    have gq := sq_le_exp (|C1| + |C2|) (π / (4 * X)) z.im hD hcX
    have hre : Real.exp (z.re ^ 2 - z.im ^ 2) ≤ Real.exp (X ^ 2) := Real.exp_le_exp.2 (by
      have : z.re ^ 2 ≤ X ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hzr 2
      nlinarith [sq_nonneg z.im])
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    show ‖(E y z - E y₀ z) * Complex.exp (z ^ 2)‖ ≤ _
    rw [norm_mul, norm_exp_sq₂]
    calc ‖E y z - E y₀ z‖ * Real.exp (z.re ^ 2 - z.im ^ 2) ≤ (‖E y z‖ + ‖E y₀ z‖) * Real.exp (X ^ 2) := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ((|C1| + |C2|) * Real.exp ((|C1| + |C2|) * z.im ^ 2)) * Real.exp (X ^ 2) := by gcongr; linarith
      _ ≤ ((|C1| + |C2|) * Real.exp (2 * (|C1| + |C2|) / (π / (4 * X)) ^ 2 * Real.exp (π / (4 * X) * |z.im|))) *
          Real.exp (X ^ 2) := by gcongr
      _ = _ := by ring

theorem gcont : ContinuationParameterContinuity := by
  intro Y _ x A B E hE hA hB hgr
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨y₀, s₀⟩ := p₀
  refine Metric.continuousAt_iff'.2 fun ε hε => ?_
  set X : ℝ := max x |s₀.re| + 1 with hX
  have hXx : x < X := by have := le_max_left x |s₀.re|; linarith
  have hX0 : 0 < X := by have := le_max_right x |s₀.re|; have := abs_nonneg s₀.re; linarith
  have hXs : |s₀.re| + 1 ≤ X := by have := le_max_right x |s₀.re|; linarith
  obtain ⟨C, hC⟩ := hgr X hXx y₀
  set Q : ℝ := Real.exp ((|s₀.im| + 1) ^ 2) with hQ
  have hQ0 : 0 < Q := Real.exp_pos _
  have key := strip hXx hX0 hE hA hB y₀ hC (δ := ε / 2 / Q) (by positivity)
  have hc0 : Continuous (E y₀) := (hE y₀).1.continuous
  have h2 := (hc0.continuousAt (x := s₀)).eventually (ball_mem_nhds (E y₀ s₀) (half_pos hε))
  have h3 : ∀ᶠ s in 𝓝 s₀, s ∈ ball s₀ 1 := ball_mem_nhds s₀ one_pos
  rw [nhds_prod_eq]
  filter_upwards [key.prod_mk (h2.and h3)] with p hp
  obtain ⟨hk, hs2, hs1⟩ := hp
  rw [mem_ball, dist_eq_norm] at hs1
  have hre : |p.2.re| ≤ X := by
    have h := Complex.abs_re_le_norm (p.2 - s₀)
    rw [Complex.sub_re] at h
    have := abs_sub_abs_le_abs_sub p.2.re s₀.re
    linarith
  have him : |p.2.im| ≤ |s₀.im| + 1 := by
    have h := Complex.abs_im_le_norm (p.2 - s₀)
    rw [Complex.sub_im] at h
    have := abs_sub_abs_le_abs_sub p.2.im s₀.im
    linarith
  have hk' := hk p.2 hre
  rw [norm_mul, norm_exp_sq₂] at hk'
  have e1 : ‖E p.1 p.2 - E y₀ p.2‖ ≤ ε / 2 := by
    have hb : Real.exp (p.2.im ^ 2 - p.2.re ^ 2) ≤ Q := by
      rw [hQ]
      apply Real.exp_le_exp.2
      have : p.2.im ^ 2 ≤ (|s₀.im| + 1) ^ 2 := by
        rw [← sq_abs p.2.im]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
      nlinarith [sq_nonneg p.2.re]
    have e11 : Real.exp (p.2.re ^ 2 - p.2.im ^ 2) * Real.exp (p.2.im ^ 2 - p.2.re ^ 2) = 1 := by
      rw [← Real.exp_add, show p.2.re ^ 2 - p.2.im ^ 2 + (p.2.im ^ 2 - p.2.re ^ 2) = 0 by ring, Real.exp_zero]
    have ee : ‖E p.1 p.2 - E y₀ p.2‖ = (‖E p.1 p.2 - E y₀ p.2‖ * Real.exp (p.2.re ^ 2 - p.2.im ^ 2)) *
        Real.exp (p.2.im ^ 2 - p.2.re ^ 2) := by rw [mul_assoc, e11, mul_one]
    rw [ee]
    calc _ ≤ (ε / 2 / Q) * Q := by gcongr
      _ = ε / 2 := by field_simp
  have e2 : ‖E y₀ p.2 - E y₀ s₀‖ < ε / 2 := by
    have h := hs2
    rw [dist_eq_norm] at h
    exact h
  show dist (E p.1 p.2) (E y₀ s₀) < ε
  rw [dist_eq_norm]
  calc ‖E p.1 p.2 - E y₀ s₀‖ = ‖(E p.1 p.2 - E y₀ p.2) + (E y₀ p.2 - E y₀ s₀)‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring
end EntireFamilies
theorem gCont : ContinuationParameterContinuity := EntireFamilies.gcont
end FontaineMazurTheory.Z
