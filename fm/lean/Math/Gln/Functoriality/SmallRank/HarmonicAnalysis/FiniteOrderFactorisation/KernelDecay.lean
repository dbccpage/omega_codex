import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.Abstract
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Smoothing
section
open MeasureTheory Filter Topology Pointwise Metric
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.FiniteOrderFactorisation
open SymplecticTransfer EisensteinContinuation.K LocalHarmonicAnalysis.CuspFormDecay
theorem fderiv_GD_eq {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {φ : M → ℂ}
    (h : Differentiable ℝ φ) (l : List (M →L[ℝ] M)) : Differentiable ℝ (IteratedDifference₅ (l.map st) φ) ∧
    ∀ m v, fderiv ℝ (IteratedDifference₅ (l.map st) φ) m v =
      IteratedDifference₅ ((l.map fun T => T.prodMap T).map st) (fun p => fderiv ℝ φ p.1 p.2) (m, v) := by
  induction l with
  | nil => exact ⟨h, fun _ _ => rfl⟩
  | cons T l ih =>
    have a : ∀ m, HasFDerivAt (fun x => IteratedDifference₅ (l.map st) φ (st T x) - IteratedDifference₅ (l.map st) φ x)
        ((fderiv ℝ (IteratedDifference₅ (l.map st) φ) (st T m)).comp (ContinuousLinearMap.id ℝ M + T) -
          fderiv ℝ (IteratedDifference₅ (l.map st) φ) m) m := fun m =>
      ((ih.1 _).hasFDerivAt.comp m ((hasFDerivAt_id m).add T.hasFDerivAt)).sub (ih.1 m).hasFDerivAt
    refine ⟨fun m => (a m).differentiableAt, fun m v => ?_⟩
    simp only [List.map_cons, IteratedDifference₅]
    rw [(a m).fderiv]
    exact congrArg₂ (· - ·) (ih.2 (st T m) (v + T v)) (ih.2 m v)
theorem norm_GD_le_mul_pow (j : ℕ) : ∀ (M : Type) [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    (φ : M → ℂ), ContDiff ℝ (j : ℕ) φ → ∀ R : ℝ, ∃ C, 0 ≤ C ∧ ∀ (ε : ℝ) (l : List (M →L[ℝ] M)) (m : M),
      0 ≤ ε → ε ≤ 1 → l.length = j → (∀ T ∈ l, ‖T‖ ≤ ε) → ‖m‖ ≤ R → ‖IteratedDifference₅ (l.map st) φ m‖ ≤ C * ε ^ j := by
  induction j with
  | zero =>
    intro M _ _ _ φ h R
    have := FiniteDimensional.proper_real M
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : M) R).exists_bound_of_continuousOn h.continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun ε l x _ _ hl _ hx => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 hl
    simpa [IteratedDifference₅] using Or.inl (hC x (by simpa using hx))
  | succ j ih =>
    intro M _ _ _ φ h R
    obtain ⟨C, hC0, hC⟩ := ih (M × M) (fun p => fderiv ℝ φ p.1 p.2)
      (((h.fderiv_right (m := (j : ℕ)) (by push_cast; exact le_rfl)).comp contDiff_fst).clm_apply contDiff_snd) (max (2 * R) 1)
    refine ⟨C * |R|, by positivity, fun ε l x h0 hε hl hY hx => ?_⟩
    obtain ⟨T, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    have hT : ‖T x‖ ≤ ε * R := (T.le_opNorm x).trans (mul_le_mul (hY T (by simp)) hx (norm_nonneg _) h0)
    have hR : 0 ≤ R := (norm_nonneg _).trans hx
    have := (convex_closedBall (0 : M) (2 * R)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := IteratedDifference₅ (l.map st) φ) (C := C * ε ^ j) (x := x) (y := st T x)
      (fun y _ => (fderiv_GD_eq (h.differentiable (by simp)) l).1 y)
      (fun y hy => ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => by
        rw [(fderiv_GD_eq (h.differentiable (by simp)) l).2]
        refine hC ε _ _ h0 hε (by simpa using hl) (fun S hS => ?_)
          (max_le_max (by simpa using hy) hv.le)
        obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hS
        have hU' := hY U (by simp [hU])
        refine ContinuousLinearMap.opNorm_le_bound _ h0 fun p => max_le ?_ ?_
        · exact (U.le_opNorm _).trans (mul_le_mul hU' (norm_fst_le p) (norm_nonneg _) h0)
        · exact (U.le_opNorm _).trans (mul_le_mul hU' (norm_snd_le p) (norm_nonneg _) h0))
      (by simp; linarith) (by
        simp only [st, mem_closedBall_zero_iff]; nlinarith [norm_add_le x (T x)])
    simp only [List.map_cons, IteratedDifference₅]
    refine this.trans ?_
    rw [st, add_sub_cancel_left, abs_of_nonneg hR, pow_succ]
    exact (mul_le_mul_of_nonneg_left hT (by positivity)).trans_eq (by ring)
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
def IsContDiffKernel (k : ℕ) (M : Type) [NormedAddCommGroup M] [NormedSpace ℝ M] (R : Subgroup H) (d : H → ℝ) (α : H → ℂ) : Prop :=
  Continuous α ∧ HasCompactSupport α ∧ (∀ V ∈ 𝓝 (1 : H), ∃ δ > (0 : ℝ), ∀ y ∈ R, d y⁻¹ ≤ δ → y ∈ V) ∧
  ∃ (mat : H → M) (T : H → M →L[ℝ] M) (c0 C : ℝ) (a : M → ℂ) (b : H → ℂ), Continuous mat ∧ 0 ≤ c0 ∧
    (∀ g x, st (T g) (mat x) = mat (g * x)) ∧ (∀ g, ‖T g‖ ≤ c0 * d g) ∧ ContDiff ℝ k a ∧
    (∀ g, ‖b g‖ ≤ C) ∧ ∀ y ∈ R, ∀ g, α (y * g) = a (mat (y * g)) * b g
variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {R : Subgroup H}
  {d : H → ℝ}
theorem kernelK {Ω : Set H} (hΩ : IsCompact Ω) : ∃ K2 : Set H, IsCompact K2 ∧ ∀ (j k : ℕ) (α : H → ℂ), j ≤ k → IsContDiffKernel k M R d α →
    tsupport α ⊆ Ω → ∃ B ε0 : ℝ, 0 ≤ B ∧ 0 < ε0 ∧
    ∀ z (ε : ℝ) (l : List H), 0 ≤ ε → ε ≤ ε0 → l.length = j → (∀ y ∈ l, y ∈ R ∧ d y⁻¹ ≤ ε) →
      ‖IteratedDifference₅ (l.map fun y u => u * y) (fun y => α (y⁻¹ * z)) 1‖ ≤ B * ε ^ j ∧
      (z ∉ K2 → IteratedDifference₅ (l.map fun y u => u * y) (fun y => α (y⁻¹ * z)) 1 = 0) := by
  obtain ⟨W, hW, W1⟩ := exists_compact_mem_nhds (1 : H)
  have hK2 := hW.mul hΩ
  refine ⟨W * Ω, hK2, fun j k α hjk h hs => ?_⟩
  obtain ⟨ac, as, near, mat, T, c0, C, a, b, mc, c00, hT, hd, ha, hb, e⟩ := h
  obtain ⟨V, hV, P, P0, P1, P2, P3⟩ := small_prod j W W1
  obtain ⟨δ, d0, hδ⟩ := near V hV
  obtain ⟨Rr, hR⟩ := hK2.exists_bound_of_continuousOn mc.continuousOn
  obtain ⟨B, B0, hB⟩ := norm_GD_le_mul_pow j _ a (ha.of_le (mod_cast hjk)) Rr
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hb 1)
  refine ⟨B * (c0 + 1) ^ j * C, min δ (1 / (c0 + 1)), by positivity, by positivity, fun z ε l e0 e1 hl hy => ?_⟩
  have Z : z ∉ W * Ω → IteratedDifference₅ (l.map fun y u => u * y) (fun y => α (y⁻¹ * z)) 1 = 0 := fun hz => by
    rw [iteratedDifference_eq_of_forall2 (g := fun _ => 0) (fun i u (_ : Unit) => u ∈ P i) j (fun i u _ h => P1 i h)
      (fun i u _ hi h => image_eq_zero_of_notMem_tsupport fun hs' => hz ⟨u, P3 i hi h, _, hs hs', by simp⟩)
      (l' := l.map fun _ => id) ?_ 0 1 () (by simp [hl]) P0, iteratedDifference_zero₃]
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun y hy' i u _ h1 => P2 i u h1 y (hδ y (hy y hy').1 ((hy y hy').2.trans (e1.trans (min_le_left _ _))))
  refine ⟨?_, Z⟩
  by_cases hz : z ∈ W * Ω
  swap
  · rw [Z hz, norm_zero]; positivity
  rw [iteratedDifference_eq_of_forall2 (g := fun m => a m * b z) (fun i u m => u ∈ R ∧ m = mat (u⁻¹ * z)) j
    (fun i u m h => h) (fun i u m hi h => by rw [h.2]; exact e _ (inv_mem h.1) z)
    (l' := (l.map fun y => T y⁻¹).map st) ?_ 0 1 (mat z) (by simp [hl]) ⟨one_mem _, by simp⟩, iteratedDifference_mul_const, norm_mul]
  · have := hB ((c0 + 1) * ε) (l.map fun y => T y⁻¹) (mat z) (by positivity)
      (by rw [← le_div_iff₀' (by positivity)]; exact e1.trans (min_le_right _ _)) (by simp [hl])
      (fun S hS => by
        obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hS
        exact (hd _).trans ((mul_le_mul_of_nonneg_left (hy y hy').2 c00).trans (by nlinarith))) (hR z hz)
    exact (mul_le_mul this (hb z) (norm_nonneg _) (by positivity)).trans_eq (by rw [mul_pow]; ring)
  · rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    rintro y hy' i u m ⟨h1, rfl⟩
    refine ⟨mul_mem h1 (hy y hy').1, ?_⟩
    rw [Function.comp, hT]; congr 1; group
variable {μ : Measure H} [μ.IsHaarMeasure]
theorem norm_iterated_difference_conv_le {Ω : Set H} (hΩ : IsCompact Ω) : ∃ K2 : Set H, IsCompact K2 ∧ ∀ (j k : ℕ) (α : H → ℂ), j ≤ k → IsContDiffKernel k M R d α →
    tsupport α ⊆ Ω → ∃ B ε0 : ℝ, 0 ≤ B ∧ 0 < ε0 ∧
    ∀ φ : H → ℂ, Continuous φ → ∀ g (A : ℝ), 0 ≤ A → ∫⁻ x in K2, ‖φ (g * x)‖ₑ ∂μ ≤ ENNReal.ofReal A →
    ∀ (ε : ℝ) (l : List H), 0 ≤ ε → ε ≤ ε0 → l.length = j → (∀ y ∈ l, y ∈ R ∧ d y⁻¹ ≤ ε) →
      ‖IteratedDifference₅ (l.map fun y u => u * y) (fun y => cv μ α φ (g * y)) 1‖ ≤ B * ε ^ j * A := by
  obtain ⟨K2, hK2, H⟩ := kernelK (M := M) (R := R) (d := d) hΩ
  refine ⟨K2, hK2, fun j k α hjk h hs => ?_⟩
  obtain ⟨B, ε0, B0, e0, H⟩ := H j k α hjk h hs
  refine ⟨B, ε0, B0, e0, fun φ hφ g A A0 hA ε l a1 a2 a3 a4 => ?_⟩
  simp only [convolution_mul_right]
  rw [(iteratedDifference_integral (fun y => ?_) _ 1).2]
  · simp only [iteratedDifference_mul_const]
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm, ENNReal.ofReal_mul (by positivity)]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_trans ?_ (mul_le_mul_right hA _))
    rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_indicator hK2.measurableSet]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ K2
    · rw [Set.indicator_of_mem hz, enorm_mul, ← ofReal_norm (IteratedDifference₅ _ _ _)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (H z ε l a1 a2 a3 a4).1) _
    · simp [(H z ε l a1 a2 a3 a4).2 hz]
  · exact ((h.1.comp (continuous_const_mul _)).mul (hφ.comp (continuous_const_mul _))).integrable_of_hasCompactSupport
      (h.2.1.comp_homeomorph (Homeomorph.mulLeft _)).mul_right
variable {H' : Type} [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] [T2Space H']
  [SecondCountableTopology H'] [MeasurableSpace H'] [BorelSpace H']
theorem norm_conv_le_of_contDiffKernel {Ω : Set H} (hΩ : IsCompact Ω) (i : H' →* H) (hi : Continuous i) : ∃ K2 : Set H, IsCompact K2 ∧ ∀ (j k : ℕ) (α : H → ℂ),
    j + 1 ≤ k → IsContDiffKernel k M R d α → tsupport α ⊆ Ω → ∃ B, 0 ≤ B ∧
    ∀ φ : H → ℂ, Continuous φ → ∀ (g : H') (A : ℝ), 0 ≤ A →
    ∫⁻ x in K2, ‖φ (i g * x)‖ₑ ∂μ ≤ ENNReal.ofReal A → ‖cv μ α φ (i g)‖ ≤ B * A ∧
    ∀ (Γ N : Subgroup H') [Countable Γ] [LocallyCompactSpace N] (ν : Measure N) (E S : Set N) (ε : ℝ), IsQ Γ N ν E → 0 ≤ ε →
    (∀ γ ∈ Γ, ∀ x, φ (i γ * x) = φ x) → (∀ x, ∫ u in E, φ (i u.1 * x) ∂ν = 0) →
    (∀ Y ∈ S, i (g⁻¹ * Y.1 * g) ∈ R ∧ d (i (g⁻¹ * Y.1 * g))⁻¹ ≤ ε) →
    (∀ u ∈ E, ∃ γ : N, γ.1 ∈ Γ ∧ ∃ Y ∈ S, ∃ w : N, (∀ Y ∈ S, w * Y = Y * w) ∧
      (∀ z, α ((i (g⁻¹ * w.1 * g))⁻¹ * z) = α z) ∧ u = γ * Y * w) →
    ‖cv μ α φ (i g)‖ ≤ B * ε ^ (j + 1) * A := by
  obtain ⟨K2, hK2, H⟩ := norm_iterated_difference_conv_le (μ := μ) (M := M) (R := R) (d := d) hΩ
  refine ⟨K2, hK2, fun j k α hjk h hs => ?_⟩
  obtain ⟨B, ε0, B0, e0, H1⟩ := H (j + 1) k α hjk h hs
  obtain ⟨B', ε', B0', e0', H0⟩ := H 0 k α (Nat.zero_le _) h hs
  refine ⟨B' + B + B' / ε0 ^ (j + 1), by positivity, fun φ hφ g A A0 hA => ?_⟩
  have b0 : ‖cv μ α φ (i g)‖ ≤ B' * A := by
    simpa [IteratedDifference₅] using H0 φ hφ _ A A0 hA 0 [] le_rfl e0'.le rfl (by simp)
  have p0 : 0 ≤ B' / ε0 ^ (j + 1) := by positivity
  refine ⟨b0.trans (mul_le_mul_of_nonneg_right (by linarith) A0), fun Γ N _ _ ν E S ε q e1 hΓ h0 hS hE => ?_⟩
  by_cases hε : ε ≤ ε0
  swap
  · refine b0.trans (mul_le_mul_of_nonneg_right ?_ A0)
    have : ε0 ^ (j + 1) ≤ ε ^ (j + 1) := pow_le_pow_left₀ e0.le (not_le.1 hε).le _
    calc B' = B' / ε0 ^ (j + 1) * ε0 ^ (j + 1) := by field_simp
      _ ≤ _ := mul_le_mul (by linarith) this (by positivity) (by positivity)
  have cc := LocalHarmonicAnalysis.CuspFormDecay.continuous_convolution_compactSupport (μ := μ) h.1 h.2.1 hφ
  have := mz q (S := S) (W := {w | (∀ Y ∈ S, w * Y = Y * w) ∧ ∀ z, α ((i (g⁻¹ * w.1 * g))⁻¹ * z) = α z})
    (f := fun u => cv μ α φ (i u.1 * i g)) (j := j) (B := B * ε ^ (j + 1) * A)
    (fun u hu => let ⟨γ, a, Y, b, w, c1, c2, c3⟩ := hE u hu; ⟨γ, a, Y, b, w, ⟨c1, c2⟩, c3⟩)
    (fun Y hY w hw => by rwa [mul_assoc, hw.1 Y hY, inv_mul_cancel_left]) (by fun_prop)
    (fun γ hγ u => by simp only [cv, Subgroup.coe_mul, map_mul, mul_assoc, hΓ _ hγ])
    (fun w hw u => by
      have : i (u * w).1 * i g = i u.1 * i g * i (g⁻¹ * w.1 * g) := by simp [mul_assoc]
      rw [this, convolution_mul_right]; simp only [hw.2, cv])
    fun L h1 h2 => by
      rw [iteratedDifference_eq_of_forall2 (g := fun y => cv μ α φ (i g * y)) (fun _ u x => x = i (g⁻¹ * u.1 * g)) L.length
        (fun _ _ _ h => h) (fun _ u x _ h => by rw [h]; congr 1; simp [mul_assoc])
        (l' := (L.map fun Y => i (g⁻¹ * Y.1 * g)).map fun y u => u * y) ?_ 0 1 1 (by simp) (by simp)]
      · refine H1 φ hφ _ A A0 hA ε _ e1 hε (by simp [h1]) fun y hy => ?_
        obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hy
        exact hS Y (h2 Y hY)
      · rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        rintro Y hY k u x rfl
        simp [mul_assoc]
  rw [integral_convolution_eq_zero_of_integral_eq_zero h.1 h.2.1 hφ q hi h0, sub_zero] at this
  simp only [OneMemClass.coe_one, map_one, one_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) A0)
theorem l2locK {Γ : Subgroup H} [Countable Γ] {D : Set H} (hD : IsFundamentalDomain Γ D μ) {φ : H → ℂ}
    (hc : Continuous φ) (hf : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) (h2 : MemLp φ 2 (μ.restrict D)) {ht : H → ℝ}
    (h1 : ∀ g, 1 ≤ ht g) {Ω : Set H} (hΩ : IsCompact Ω) {C r : ℝ}
    (h : ∀ g x, {γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.Finite ∧ ({γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.ncard : ℝ) ≤ C * ht g ^ r) :
    ∃ C' : ℝ, ∀ g, ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ∂μ ≤ ENNReal.ofReal (C' * ht g ^ |r|) := by
  have hm : Measurable fun x => ‖φ x‖ₑ ^ 2 := hc.measurable.enorm.pow_const 2
  have fin : ∫⁻ x in D, ‖φ x‖ₑ ^ 2 ∂μ ≠ ⊤ := by
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by simp) (by simp) h2.eLpNorm_lt_top
    simpa using this.ne
  refine ⟨(μ Ω).toReal + |C| * (∫⁻ x in D, ‖φ x‖ₑ ^ 2 ∂μ).toReal, fun g => ?_⟩
  have hS : MeasurableSet ((g⁻¹ * ·) ⁻¹' Ω) := hΩ.measurableSet.preimage (measurable_const_mul _)
  have k : ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (C * ht g ^ r) * ∫⁻ x in D, ‖φ x‖ₑ ^ 2 ∂μ := by
    have e0 : ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ^ 2 ∂μ = ∫⁻ x, ((g⁻¹ * ·) ⁻¹' Ω).indicator (fun x => ‖φ x‖ₑ ^ 2) x ∂μ := by
      rw [← lintegral_indicator hΩ.measurableSet, ← lintegral_mul_left_eq_self (((g⁻¹ * ·) ⁻¹' Ω).indicator _) g]
      exact lintegral_congr fun x => by by_cases hx : x ∈ Ω <;> simp [hx]
    rw [e0, hD.lintegral_eq_tsum'', ← lintegral_tsum, ← lintegral_const_mul' _ _ (by simp)]
    · refine lintegral_mono fun x => ?_
      have e : ∀ γ : Γ, ((g⁻¹ * ·) ⁻¹' Ω).indicator (fun x => ‖φ x‖ₑ ^ 2) (γ • x) =
          {γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.indicator (fun _ => ‖φ x‖ₑ ^ 2) γ := fun γ => by
        show ((g⁻¹ * ·) ⁻¹' Ω).indicator (fun x => ‖φ x‖ₑ ^ 2) (γ.1 * x) = _
        by_cases hx : g⁻¹ * (γ.1 * x) ∈ Ω <;> simp [hx, mul_assoc, hf _ γ.2]
      simp only [e]
      rw [← tsum_subtype, ENNReal.tsum_set_const]
      refine mul_le_mul_left ?_ _
      rw [← (h g x).1.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (h g x).2
    · exact fun γ => ((hm.indicator hS).comp (measurable_const_mul γ.1)).aemeasurable
  have p1 : 1 ≤ ht g ^ |r| := Real.one_le_rpow (h1 g) (abs_nonneg _)
  calc _ ≤ ∫⁻ x in Ω, 1 + ‖φ (g * x)‖ₑ ^ 2 ∂μ := lintegral_mono fun x => by
        rcases le_total ‖φ (g * x)‖ₑ 1 with a | a
        exacts [a.trans le_self_add, (le_self_pow₀ a two_ne_zero).trans le_add_self]
    _ = μ Ω + ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ^ 2 ∂μ := by rw [lintegral_add_left measurable_const]; simp
    _ ≤ ENNReal.ofReal ((μ Ω).toReal * ht g ^ |r|) + ENNReal.ofReal (|C| * ht g ^ |r|) *
        ENNReal.ofReal (∫⁻ x in D, ‖φ x‖ₑ ^ 2 ∂μ).toReal := by
      rw [ENNReal.ofReal_toReal fin]
      refine add_le_add ?_ (k.trans (mul_le_mul_left (ofReal_mono (h1 g)) _))
      exact (ENNReal.ofReal_toReal hΩ.measure_lt_top.ne).symm.le.trans
        (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right ENNReal.toReal_nonneg p1))
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
end UnitaryWhittaker.R.FiniteOrderFactorisation
end
end
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.FiniteOrderFactorisation
open SimpleTraceFormula.CuspFormSmoothing LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField SymplecticTransfer WhittakerFunctionals EisensteinContinuation.K
open LocalHarmonicAnalysis.Red hiding aT
open LocalHarmonicAnalysis.CuspFormDecay hiding pI continuous_archimedeanEntries matL dL
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {D : AD F R B} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {j : H →* GL ι (R × B)} {Γ : Subgroup H}
theorem conv_decay_of_contDiffKernel (P : KD D ι) [Countable Γ] (μ : Measure H) [μ.IsHaarMeasure] {S : Set H}
    (hS : IsFundamentalDomain Γ S μ) {𝒩 : Set (Subgroup H)} (h𝒩 : ∀ c, (∃ b, c < b) → ComapUnipotentRadical j c ∈ 𝒩)
    (emb : IsClosedEmbedding j)
    (sieg : ∃ (ω : Set (GL ι (R × B))) (E : Set (ι → (R × B)ˣ)) (c r : ℝ),
      IsCompact ω ∧ IsCompact E ∧ (∀ u ∈ ω, IsUpperUnitriangularGL u) ∧ ∀ g : H, ∃ γ ∈ Γ, ∃ u ∈ ω, ∃ t, ∃ d ∈ E,
      ∃ k ∈ P.K, (∀ i j, i ≤ j → -c ≤ t i - t j) ∧ |∑ i, t i| ≤ r ∧ j (γ * g) = u * aT t * (dU d * k))
    (count : ∀ {Ω : Set H}, IsCompact Ω → ∀ {ω Y : Set (GL ι (R × B))}, IsCompact ω → IsCompact Y →
      ∃ (N : H → ℝ) (b : ℝ) (p : ℕ), 0 ≤ b ∧ (∀ g, 1 ≤ N g) ∧
      (∀ g x, {γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.Finite ∧ ({γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.ncard : ℝ) ≤ 1 * N g ^ (1 : ℝ)) ∧
      ∀ g, ∀ υ ∈ ω, ∀ k ∈ Y, ∀ τ h, 0 ≤ h → (∀ i, |τ i| ≤ h) → j g = υ * aT τ * k → N g ≤ b * Real.exp h ^ p)
    (isQ : ∀ (c : ι) [LocallyCompactSpace (ComapUnipotentRadical j c)], ∃ ν E, IsQ Γ (ComapUnipotentRadical j c) ν E)
    (mk : ∀ (c : ι) (u : GL ι (R × B)), Rad (wc c) u.val → ∃ h, j h = u)
    (rat : ∀ η, ∃ h ∈ Γ, j h = D.rat η)
    {Ω₀ : Set H} (hΩ₀ : IsCompact Ω₀) : ∃ k : ℕ, ∀ a : H → ℂ, IsContDiffKernel k (ι → ι → R) (pF.comp j).ker (fun g => dL (j g)) a →
      tsupport a ⊆ Ω₀ → (∀ᶠ w in 𝓝 (1 : GL ι (R × B)), pI w = 1 → ∀ y z, j y = w → a (y⁻¹ * z) = a z) →
      ∀ φ ∈ C2 Γ 𝒩 μ S, ∃ C, ∀ g, ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ g‖ ≤ C := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun a _ _ _ φ _ => ⟨_, fun g => by rw [emb.injective (Subsingleton.elim (j g) (j 1))]⟩⟩
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨ω, E, c, r, hω, hE, hU, h4⟩ := sieg
  have hΩ := (hE.image continuous_dU).mul P.cpt
  set Ω := dU '' E * (P.K : Set (GL ι (R × B)))
  obtain ⟨K2, hK2, Hc⟩ := norm_conv_le_of_contDiffKernel (μ := μ) (M := ι → ι → R) (R := (pF.comp j).ker) (d := fun g => dL (j g)) hΩ₀ (MonoidHom.id H) continuous_id
  obtain ⟨N, B1, p, B10, N1, Nc, hB1⟩ := count hK2 hω hΩ
  obtain ⟨ρ, eρ⟩ : ∃ ρ : ℝ, ρ = |(1 : ℝ)| := ⟨_, rfl⟩
  set n := Fintype.card ι
  set D' := |r| + n * (2 * n * |c|)
  obtain ⟨J, hJ⟩ := exists_nat_ge (((n * p : ℕ) : ℝ) * (|ρ| + (0 : ℕ)))
  refine ⟨J + 1, fun a ka ts aw φ hφ => ?_⟩
  obtain ⟨C, hC⟩ := l2locK hS hφ.1 hφ.2.1 hφ.2.2.1 N1 hK2 Nc
  rw [← eρ] at hC
  obtain ⟨b, b0, Hc⟩ := Hc J (J + 1) a le_rfl ka ts
  have Hg := fun g => Hc φ hφ.1 g _ (mul_nonneg (abs_nonneg C) (Real.rpow_nonneg (zero_le_one.trans (N1 g)) _))
    ((hC g).trans (ofReal_mono (N1 _)))
  have key : ∀ c0 : ι, (∃ b, c0 < b) → ∃ B', ∀ g : H, ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ τ s, j g = υ * aT τ * k →
      0 ≤ s → (∀ i, |τ i| ≤ D' + n * s) → (∀ a b, a ≤ c0 → c0 < b → s ≤ τ a - τ b) →
      ‖LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ g‖ * N g ^ 0 ≤ B' := fun c0 hc0 => by
    have : LocallyCompactSpace (ComapUnipotentRadical j c0) := locallyCompactSpace_closed_subgroup ((isClosed_unipotentRadicalGL _).preimage emb.continuous)
    obtain ⟨ν, E', q⟩ := isQ c0
    obtain ⟨K, hK, hEK⟩ := q.2.2.2
    obtain ⟨T, hT, hTN, hred⟩ := reduce D c0 (hK.image (emb.continuous.comp continuous_subtype_val))
      (by rintro _ ⟨u, -, rfl⟩; exact mem_unipotentRadicalGL.1 u.2) (conj_unif' hω (conj_unif' hΩ aw))
    obtain ⟨R0, hR0⟩ := (hω.prod (hT.union hT.inv)).exists_bound_of_continuousOn
      (f := fun p => matL (p.1⁻¹ * p.2 * p.1)) (continuous_archimedeanMatrix₂.comp (by fun_prop)).continuousOn
    obtain ⟨R1, hR1⟩ := (hΩ.union hΩ.inv).exists_bound_of_continuousOn continuous_archimedeanMatrix₂.continuousOn
    set c3 : ℝ := n * (n * (|R1| * |R0|) * |R1|) with hc3
    refine ⟨_, fun g υ hυ k hk τ s eg s0 hH hs => arith (t := 1) (a := Real.exp s) (r := |ρ|) (C := |C|) (c3 := c3) (c := n * p)
      (J := J + 1) (B1 := B1 * Real.exp D' ^ p) one_pos (Real.one_le_exp s0) (N1 _) ?_ b0 (by positivity)
      (abs_nonneg _) (abs_nonneg _) (by push_cast at hJ ⊢; linarith) ((Hg g).2 Γ (ComapUnipotentRadical j c0) ν E' {Y | j Y.1 ∈ T} (c3 / Real.exp s) q
        (by positivity) hφ.2.1 (hφ.2.2.2 _ (h𝒩 c0 hc0) ν E' q) (fun Y hY => ⟨?_, ?_⟩) fun u hu => ?_)⟩
    · refine (hB1 g υ hυ k hk τ _ (by positivity) hH eg).trans_eq ?_
      rw [Real.exp_add, Real.exp_nat_mul, mul_pow, ← pow_mul, mul_assoc]
    · show pF (j (g⁻¹ * Y.1 * g)) = 1
      simp [(hTN _ hY).2]
    · have k1 : ∀ Z ∈ T ∪ T⁻¹, Rad (wc c0) Z.val → d1 ((j g)⁻¹ * Z * j g) ≤ c3 / Real.exp s := fun Z h1 h2 => by
        have b0 := (contract (conj_U (hU υ hυ) h2) fun x y h => hs x y (wc_lt_wc_iff.1 h).1 (wc_lt_wc_iff.1 h).2).trans
          (mul_le_mul_of_nonneg_left ((hR0 (υ, Z) ⟨hυ, h1⟩).trans (le_abs_self _)) (Real.exp_pos _).le)
        have b1 := (hR1 k (.inl hk)).trans (le_abs_self _)
        have b2 := (hR1 k⁻¹ (.inr (by simpa using hk))).trans (le_abs_self _)
        have : 0 ≤ d1 ((aT τ)⁻¹ * (υ⁻¹ * Z * υ) * aT τ) := norm_nonneg _
        rw [show (j g)⁻¹ * Z * j g = k⁻¹ * ((aT τ)⁻¹ * (υ⁻¹ * Z * υ) * aT τ) * k by rw [eg]; group]
        calc _ ≤ _ := d1_conj k _
          _ ≤ n * (n * (|R1| * (Real.exp (-s) * |R0|)) * |R1|) := by gcongr
          _ = _ := by rw [hc3, Real.exp_neg]; ring
      simp only [MonoidHom.id_apply, map_inv, map_mul, dL, inv_inv]
      refine max_le ?_ (k1 _ (.inl hY) (mem_unipotentRadicalGL.1 Y.2))
      simpa [mul_assoc] using k1 (j Y.1)⁻¹ (.inr (by simpa using hY)) (mem_unipotentRadicalGL.1 (inv_mem Y.2))
    · obtain ⟨η, h1, Y, h2, w, h3, h4, h5, h6⟩ := hred _ ⟨u, hEK hu, rfl⟩
      have mkN : ∀ u, Rad (wc c0) u.val → ∃ y : ComapUnipotentRadical j c0, j y.1 = u := fun u hu =>
        let ⟨h, e⟩ := mk c0 u hu; ⟨⟨h, by rw [Subgroup.mem_comap, e]; exact mem_unipotentRadicalGL.2 hu⟩, e⟩
      obtain ⟨y1, y1Γ, e1⟩ := rat η
      obtain ⟨yY, eY⟩ := mkN Y (hTN Y h2).1
      obtain ⟨yw, ew⟩ := mkN w h4
      refine ⟨⟨y1, by rw [Subgroup.mem_comap, e1]; exact mem_unipotentRadicalGL.2 h1⟩, y1Γ, yY, by rwa [mem_setOf_eq, eY], yw,
        fun Y' hY' => Subtype.ext (emb.injective ?_), fun z => ?_, Subtype.ext (emb.injective ?_)⟩
      · simp only [Subgroup.coe_mul, map_mul, eY, ew]; exact fin_comm (hTN _ hY').2 h5
      · have h7 : pI (υ⁻¹ * w * υ) = 1 := by simp [h5]
        refine h3 υ hυ k hk (by simp [h5]) _ z ?_
        simp only [MonoidHom.id_apply, map_inv, map_mul, ew]
        rw [show (j g)⁻¹ * w * j g = k⁻¹ * ((aT τ)⁻¹ * ((υ⁻¹ * w * υ) * aT τ)) * k by rw [eg]; group,
          fin_comm (aT_F τ) h7, inv_mul_cancel_left]
      · simp only [Subgroup.coe_mul, map_mul, e1, eY, ew]; exact h6
  choose! B' hB' using key
  obtain ⟨B2, h2⟩ := (Set.finite_range B').bddAbove
  refine ⟨max B2 (b * 1 ^ 0 * |C| * (B1 * Real.exp D' ^ p) ^ (|ρ| + (0 : ℕ)) *
    (1 : ℝ) ^ (((0 : ℕ) : ℝ) * (|ρ| + (0 : ℕ)) - (0 : ℕ))), fun g => ?_⟩
  obtain ⟨γ, hγ, υ, hυ, τ, d, hd, k, hk, ht, hr, e1⟩ := h4 g
  have eφ : LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ g = LocalHarmonicAnalysis.CuspFormDecay.cv μ a φ (γ * g) := by
    simp only [LocalHarmonicAnalysis.CuspFormDecay.cv, mul_assoc, hφ.2.1 γ hγ]
  have kΩ : dU d * k ∈ Ω := ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩
  rw [eφ, ← mul_one ‖_‖, ← pow_zero (N (γ * g))]
  rcases comb (monoEquivOfFin ι rfl) (abs_nonneg c) (abs_nonneg r)
    (fun a b h => (neg_le_neg (le_abs_self c)).trans (ht a b h.le)) (hr.trans (le_abs_self r))
    with h | ⟨c0, hc0, s, s0, h3, h4⟩
  · exact le_max_of_le_right (arith (t := 1) (a := 1) (c3 := 1) (c := 0) (J := 0) (B1 := B1 * Real.exp D' ^ p)
      one_pos le_rfl (N1 _) (by rw [pow_zero, mul_one]; exact hB1 _ υ hυ _ kΩ τ _ (by positivity) h e1) b0 zero_le_one
      (abs_nonneg C) (abs_nonneg ρ) (by simp) (by simpa using (Hg (γ * g)).1))
  · exact le_max_of_le_left ((hB' c0 hc0 _ υ hυ _ kΩ τ s e1 s0 h3 h4).trans (h2 ⟨c0, rfl⟩))
end UnitaryWhittaker.R.FiniteOrderFactorisation
end
end
