import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.RapidDecay
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
import Gln.Functoriality.SmallRank.Heights.RationalPoints.BoundedHeightCount
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticBasic
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.IwasawaDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.UnitriangularMatrices
section
open MeasureTheory Filter Topology Pointwise
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.CuspFormDecay
open SymplecticTransfer EisensteinContinuation.K
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
def Ker (M : Type) [NormedAddCommGroup M] [NormedSpace ℝ M] (R : Subgroup H) (d : H → ℝ) (α : H → ℂ) : Prop :=
  Continuous α ∧ HasCompactSupport α ∧ (∀ V ∈ 𝓝 (1 : H), ∃ δ > (0 : ℝ), ∀ y ∈ R, d y⁻¹ ≤ δ → y ∈ V) ∧
  ∃ (mat : H → M) (T : H → M →L[ℝ] M) (c0 C : ℝ) (a : M → ℂ) (b : H → ℂ), Continuous mat ∧ 0 ≤ c0 ∧
    (∀ g x, st (T g) (mat x) = mat (g * x)) ∧ (∀ g, ‖T g‖ ≤ c0 * d g) ∧ ContDiff ℝ (⊤ : ℕ∞) a ∧
    (∀ g, ‖b g‖ ≤ C) ∧ ∀ y ∈ R, ∀ g, α (y * g) = a (mat (y * g)) * b g
variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {R : Subgroup H}
  {d : H → ℝ} {α : H → ℂ}
theorem kernel (h : Ker M R d α) : ∃ K2 : Set H, IsCompact K2 ∧ tsupport α ⊆ K2 ∧ ∀ j : ℕ, ∃ B ε0 : ℝ, 0 ≤ B ∧ 0 < ε0 ∧
    ∀ z (ε : ℝ) (l : List H), 0 ≤ ε → ε ≤ ε0 → l.length = j → (∀ y ∈ l, y ∈ R ∧ d y⁻¹ ≤ ε) →
      ‖IteratedDifference₅ (l.map fun y u => u * y) (fun y => α (y⁻¹ * z)) 1‖ ≤ B * ε ^ j ∧
      (z ∉ K2 → IteratedDifference₅ (l.map fun y u => u * y) (fun y => α (y⁻¹ * z)) 1 = 0) := by
  obtain ⟨ac, as, near, mat, T, c0, C, a, b, mc, c00, hT, hd, ha, hb, e⟩ := h
  obtain ⟨W, hW, W1⟩ := exists_compact_mem_nhds (1 : H)
  have hK2 := hW.mul as
  refine ⟨W * tsupport α, hK2, fun x hx => ⟨1, mem_of_mem_nhds W1, x, hx, one_mul _⟩, fun j => ?_⟩
  obtain ⟨V, hV, P, P0, P1, P2, P3⟩ := small_prod j W W1
  obtain ⟨δ, d0, hδ⟩ := near V hV
  obtain ⟨Rr, hR⟩ := hK2.exists_bound_of_continuousOn mc.continuousOn
  obtain ⟨B, B0, hB⟩ := norm_iteratedDifference_le_mul_pow j _ a ha Rr
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hb 1)
  refine ⟨B * (c0 + 1) ^ j * C, min δ (1 / (c0 + 1)), by positivity, by positivity, fun z ε l e0 e1 hl hy => ?_⟩
  have Z : z ∉ W * tsupport α → IteratedDifference₅ (l.map fun y u => u * y) (fun y => α (y⁻¹ * z)) 1 = 0 := fun hz => by
    rw [iteratedDifference_eq_of_forall2 (g := fun _ => 0) (fun i u (_ : Unit) => u ∈ P i) j (fun i u _ h => P1 i h)
      (fun i u _ hi h => image_eq_zero_of_notMem_tsupport fun hs => hz ⟨u, P3 i hi h, _, hs, by simp⟩)
      (l' := l.map fun _ => id) ?_ 0 1 () (by simp [hl]) P0, iteratedDifference_zero₃]
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun y hy' i u _ h1 => P2 i u h1 y (hδ y (hy y hy').1 ((hy y hy').2.trans (e1.trans (min_le_left _ _))))
  refine ⟨?_, Z⟩
  by_cases hz : z ∈ W * tsupport α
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
def cv (μ : Measure H) (α φ : H → ℂ) (g : H) : ℂ := ∫ x, α x * φ (g * x) ∂μ
theorem convolution_mul_right (α φ : H → ℂ) (g y : H) : cv μ α φ (g * y) = ∫ z, α (y⁻¹ * z) * φ (g * z) ∂μ := by
  rw [← integral_mul_left_eq_self _ y, cv]; simp [mul_assoc]
theorem diff (h : Ker M R d α) : ∃ K2 : Set H, IsCompact K2 ∧ ∀ j : ℕ, ∃ B ε0 : ℝ, 0 ≤ B ∧ 0 < ε0 ∧
    ∀ φ : H → ℂ, Continuous φ → ∀ g (A : ℝ), 0 ≤ A → ∫⁻ x in K2, ‖φ (g * x)‖ₑ ∂μ ≤ ENNReal.ofReal A →
    ∀ (ε : ℝ) (l : List H), 0 ≤ ε → ε ≤ ε0 → l.length = j → (∀ y ∈ l, y ∈ R ∧ d y⁻¹ ≤ ε) →
      ‖IteratedDifference₅ (l.map fun y u => u * y) (fun y => cv μ α φ (g * y)) 1‖ ≤ B * ε ^ j * A := by
  obtain ⟨K2, hK2, -, H⟩ := kernel h
  refine ⟨K2, hK2, fun j => ?_⟩
  obtain ⟨B, ε0, B0, e0, H⟩ := H j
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
theorem continuous_convolution_compactSupport (ac : Continuous α) (as : HasCompactSupport α) {φ : H → ℂ} (hφ : Continuous φ) :
    Continuous (cv μ α φ) :=
  WhittakerL2Bounds.conv_cont (j := id) measurable_id (ac.integrable_of_hasCompactSupport as) hφ (WhittakerL2Bounds.LocallyBoundedOnSupport.of_cpt as hφ)
variable {H' : Type} [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] [T2Space H']
  [SecondCountableTopology H'] [MeasurableSpace H'] [BorelSpace H']
theorem integral_convolution_eq_zero_of_integral_eq_zero (ac : Continuous α) (as : HasCompactSupport α) {φ : H → ℂ} (hφ : Continuous φ)
    {Γ N : Subgroup H'} [LocallyCompactSpace N] {ν : Measure N} {E : Set N} (q : IsQ Γ N ν E) {i : H' →* H}
    (hi : Continuous i) (h0 : ∀ x, ∫ u in E, φ (i u.1 * x) ∂ν = 0) (g : H) :
    ∫ u in E, cv μ α φ (i u.1 * g) ∂ν = 0 := by
  have := q.1
  obtain ⟨K, hK, hE⟩ := q.2.2.2
  have e : ∀ x, cv μ α φ x = ∫ z in tsupport α, α z * φ (x * z) ∂μ := fun x =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]).symm
  simp only [e]
  rw [integral_integral_swap (μ := ν.restrict E) (ν := μ.restrict (tsupport α))
    (f := fun u z => α z * φ (i u.1 * g * z)) (by
      rw [Measure.prod_restrict]
      exact ((show Continuous fun p : N × H => α p.2 * φ (i p.1.1 * g * p.2) by
        fun_prop).continuousOn.integrableOn_compact (hK.prod as)).mono_set (Set.prod_mono hE subset_rfl))]
  simp [integral_const_mul, mul_assoc, h0]
theorem core (h : Ker M R d α) (i : H' →* H) (hi : Continuous i) : ∃ K2 : Set H, IsCompact K2 ∧ ∀ j : ℕ, ∃ B, 0 ≤ B ∧
    ∀ φ : H → ℂ, Continuous φ → ∀ (g : H') (A : ℝ), 0 ≤ A →
    ∫⁻ x in K2, ‖φ (i g * x)‖ₑ ∂μ ≤ ENNReal.ofReal A → ‖cv μ α φ (i g)‖ ≤ B * A ∧
    ∀ (Γ N : Subgroup H') [Countable Γ] [LocallyCompactSpace N] (ν : Measure N) (E S : Set N) (ε : ℝ), IsQ Γ N ν E → 0 ≤ ε →
    (∀ γ ∈ Γ, ∀ x, φ (i γ * x) = φ x) → (∀ x, ∫ u in E, φ (i u.1 * x) ∂ν = 0) →
    (∀ Y ∈ S, i (g⁻¹ * Y.1 * g) ∈ R ∧ d (i (g⁻¹ * Y.1 * g))⁻¹ ≤ ε) →
    (∀ u ∈ E, ∃ γ : N, γ.1 ∈ Γ ∧ ∃ Y ∈ S, ∃ w : N, (∀ Y ∈ S, w * Y = Y * w) ∧
      (∀ z, α ((i (g⁻¹ * w.1 * g))⁻¹ * z) = α z) ∧ u = γ * Y * w) →
    ‖cv μ α φ (i g)‖ ≤ B * ε ^ (j + 1) * A := by
  obtain ⟨K2, hK2, H⟩ := diff (μ := μ) h
  refine ⟨K2, hK2, fun j => ?_⟩
  obtain ⟨B, ε0, B0, e0, H1⟩ := H (j + 1)
  obtain ⟨B', ε', B0', e0', H0⟩ := H 0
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
  have cc := continuous_convolution_compactSupport (μ := μ) h.1 h.2.1 hφ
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
theorem ofReal_mono {C r x : ℝ} (hx : 1 ≤ x) : ENNReal.ofReal (C * x ^ r) ≤ ENNReal.ofReal (|C| * x ^ |r|) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hx (le_abs_self _))
    (by positivity) (abs_nonneg _))
theorem arith {t a x B X B1 c3 C r : ℝ} {c J N : ℕ} (ht : 0 < t) (ha : t ≤ a) (hx : 1 ≤ x) (h : x ≤ B1 * a ^ c)
    (B0 : 0 ≤ B) (c0 : 0 ≤ c3) (C0 : 0 ≤ C) (r0 : 0 ≤ r) (hJ : c * (r + N) ≤ J) (hX : X ≤ B * (c3 / a) ^ J * (C * x ^ r)) :
    X * x ^ N ≤ B * c3 ^ J * C * B1 ^ (r + N) * t ^ (c * (r + N) - J) := by
  have a0 := ht.trans_le ha
  have B10 : 0 ≤ B1 := nonneg_of_mul_nonneg_left (by linarith) (pow_pos a0 c)
  have e1 : x ^ (r + N) ≤ B1 ^ (r + N) * a ^ (c * (r + N)) := by
    rw [Real.rpow_natCast_mul a0.le, ← Real.mul_rpow B10 (by positivity)]
    exact Real.rpow_le_rpow (by linarith) h (by positivity)
  have e2 : a ^ (c * (r + N) - J) ≤ t ^ (c * (r + N) - J) := Real.rpow_le_rpow_of_nonpos ht ha (by linarith)
  calc X * x ^ N ≤ B * (c3 / a) ^ J * (C * x ^ r) * x ^ N := by gcongr
    _ = B * (c3 / a) ^ J * C * x ^ (r + N) := by rw [Real.rpow_add (by linarith), Real.rpow_natCast]; ring
    _ ≤ B * (c3 / a) ^ J * C * (B1 ^ (r + N) * a ^ (c * (r + N))) := by gcongr
    _ = B * c3 ^ J * C * B1 ^ (r + N) * a ^ (c * (r + N) - J) := by
      rw [Real.rpow_sub a0, Real.rpow_natCast, div_pow]; ring
    _ ≤ _ := by gcongr
theorem lintegral_local_le_height_pow_of_memL2 {Γ : Subgroup H} [Countable Γ] {D : Set H} (hD : IsFundamentalDomain Γ D μ) {φ : H → ℂ}
    (hc : Continuous φ) (hf : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) (h2 : MemLp φ 2 (μ.restrict D)) {ht : H → ℝ}
    (h1 : ∀ g, 1 ≤ ht g) {Ω : Set H} (hΩ : IsCompact Ω) {C r : ℝ}
    (h : ∀ g x, {γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.Finite ∧ ({γ : Γ | g⁻¹ * γ.1 * x ∈ Ω}.ncard : ℝ) ≤ C * ht g ^ r) :
    ∃ C r : ℝ, ∀ g, ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ∂μ ≤ ENNReal.ofReal (C * ht g ^ r) := by
  have hm : Measurable fun x => ‖φ x‖ₑ ^ 2 := hc.measurable.enorm.pow_const 2
  have fin : ∫⁻ x in D, ‖φ x‖ₑ ^ 2 ∂μ ≠ ⊤ := by
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by simp) (by simp) h2.eLpNorm_lt_top
    simpa using this.ne
  refine ⟨(μ Ω).toReal + |C| * (∫⁻ x in D, ‖φ x‖ₑ ^ 2 ∂μ).toReal, |r|, fun g => ?_⟩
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
end LocalHarmonicAnalysis.CuspFormDecay
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.CuspFormDecay
open SymplecticTransfer AdelicSymplecticBasics EisensteinContinuation.K
open SymplecticTransfer.IteratedFiniteDifferences (AA toAdeles adeleFinitePart adeleOfInfinitePart approx_cpt inf_add_fin continuous_adeleFinitePart)
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {c : ι}
section alg
variable {A B : Type} [CommRing A] [CommRing B]
def wc (c : ι) : ι → ℤ := fun a => if a ≤ c then 1 else 0
theorem wc_lt_wc_iff {a b : ι} : wc c b < wc c a ↔ a ≤ c ∧ c < b := by
  simp only [wc, ← not_le (a := b)]; split_ifs <;> simp_all
def mk (c : ι) (X : Matrix ι ι A) : Matrix ι ι A := of fun a b => if wc c b < wc c a then X a b else 0
theorem mk_apply (X : Matrix ι ι A) (a b) : mk c X a b = if wc c b < wc c a then X a b else 0 := rfl
theorem mk_mul (X Y : Matrix ι ι A) : mk c X * mk c Y = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [mk_apply, mk_apply]
  split_ifs with h h'
  · exact absurd (wc_lt_wc_iff.1 h).2 (not_lt.2 (wc_lt_wc_iff.1 h').1)
  all_goals simp
theorem mk_add (X Y : Matrix ι ι A) : mk c (X + Y) = mk c X + mk c Y := by
  ext a b; simp only [mk_apply, Matrix.add_apply]; split_ifs <;> simp
theorem mk_zero : mk c (0 : Matrix ι ι A) = 0 := by ext a b; simp [mk_apply]
def uX (c : ι) (X : Matrix ι ι A) : GL ι A :=
  ⟨1 + mk c X, 1 - mk c X, by simp [mul_sub, add_mul, mk_mul], by simp [sub_mul, mul_add, mk_mul]⟩
theorem unipotentOfMatrix_val (X : Matrix ι ι A) : (uX c X).val = 1 + mk c X := rfl
theorem unipotentOfMatrix_add (X Y : Matrix ι ι A) : uX c (X + Y) = uX c X * uX c Y :=
  Units.ext (by simp [unipotentOfMatrix_val, mk_add, mul_add, add_mul, mk_mul, add_assoc])
theorem unipotentOfMatrix_zero : uX c (0 : Matrix ι ι A) = 1 := Units.ext (by simp [unipotentOfMatrix_val, mk_zero])
theorem map_unipotentOfMatrix (f : A →+* B) (X : Matrix ι ι A) : GeneralLinearGroup.map f (uX c X) = uX c (X.map f) :=
  Units.ext (Matrix.ext fun a b => by
    show f ((1 + mk c X) a b) = (1 + mk c (X.map f)) a b
    simp only [Matrix.add_apply, mk_apply, map_add, one_apply, Matrix.map_apply]; split_ifs <;> simp)
theorem continuous_unipotentOfMatrix [TopologicalSpace A] [IsTopologicalRing A] : Continuous (uX c : Matrix ι ι A → _) := by
  have h (a b) : Continuous fun X : Matrix ι ι A => mk c X a b := by
    simp only [mk_apply]; split_ifs
    exacts [continuous_id.matrix_elem a b, continuous_const]
  exact cont_gl (fun a b => continuous_const.add (h a b)) fun a b => continuous_const.sub (h a b)
theorem rad_wc_uX_val (X : Matrix ι ι A) : Rad (wc c) (uX c X).val := fun a b h => by
  rw [unipotentOfMatrix_val, Matrix.add_apply, mk_apply, if_neg (not_lt.2 h), add_zero]
theorem uX_val_eq_self_of_rad {u : GL ι A} (h : Rad (wc c) u.val) : uX c u.val = u := Units.ext (Matrix.ext fun a b => by
  rw [unipotentOfMatrix_val, Matrix.add_apply, mk_apply]; split_ifs with e
  · rw [one_apply_ne (fun e' => by simp [e'] at e), zero_add]
  · rw [add_zero, h a b (not_lt.1 e)])
end alg
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
abbrev pI : GL ι (RR F S0) →* GL ι (InfinitePlace F → ℝ) := GeneralLinearGroup.map (RingHom.fst _ _)
abbrev pS : GL ι (RR F S0) →* GL ι ((v : S0) → Fv F v.1) := GeneralLinearGroup.map (RingHom.snd _ _)
theorem p_ext {a b : GL ι (RR F S0)} (h : pI a = pI b) (h' : pS a = pS b) : a = b :=
  Units.ext (Matrix.ext fun i j => Prod.ext (congrArg (fun g : GL ι _ => g.val i j) h)
    (congrArg (fun g : GL ι _ => g.val i j) h'))
variable (F S0 ι) in
def ArchimedeanSubgroupGL : Subgroup (AdelicGL F S0 ι) := (pS (ι := ι) (S0 := S0)).ker.prod ⊥
theorem mem_archimedeanSubgroupGL_iff {g : AdelicGL F S0 ι} : g ∈ ArchimedeanSubgroupGL ι F S0 ↔ pS g.1 = 1 ∧ g.2 = 1 := Iff.rfl
theorem finite_comm_archimedeanSubgroupGL {Y w : AdelicGL F S0 ι} (hY : Y ∈ ArchimedeanSubgroupGL ι F S0) (hw : pI w.1 = 1) : w * Y = Y * w :=
  Prod.ext (p_ext (by simp [hw]) (by simp [(mem_archimedeanSubgroupGL_iff.1 hY).1])) (by simp [(mem_archimedeanSubgroupGL_iff.1 hY).2])
theorem conj_mem_RL {Y : AdelicGL F S0 ι} (hY : Y ∈ ArchimedeanSubgroupGL ι F S0) (g) : g⁻¹ * Y * g ∈ ArchimedeanSubgroupGL ι F S0 :=
  mem_archimedeanSubgroupGL_iff.2 ⟨by simp [(mem_archimedeanSubgroupGL_iff.1 hY).1], by simp [(mem_archimedeanSubgroupGL_iff.1 hY).2]⟩
def uA (c : ι) (X : ι × ι → AA F S0) : AdelicGL F S0 ι :=
  (uX c (of fun a b => (X (a, b)).1), uX c (of fun a b => (X (a, b)).2))
theorem adelicUnipotent_add₂ (X Y : ι × ι → AA F S0) : uA c (X + Y) = uA c X * uA c Y :=
  Prod.ext (by simp only [uA, Prod.fst_mul, ← unipotentOfMatrix_add]; rfl) (by simp only [uA, Prod.snd_mul, ← unipotentOfMatrix_add]; rfl)
theorem adelicUnipotent_zero : uA c (0 : ι × ι → AA F S0) = 1 := Prod.ext unipotentOfMatrix_zero unipotentOfMatrix_zero
theorem continuous_adelicUnipotent₂ : Continuous (uA c : (ι × ι → AA F S0) → _) :=
  (continuous_unipotentOfMatrix.comp (continuous_matrix fun a b => by simp only [of_apply]; fun_prop)).prodMk
    (continuous_unipotentOfMatrix.comp (continuous_matrix fun a b => by simp only [of_apply]; fun_prop))
theorem adelicUnipotent_rational₂ (q : ι × ι → F) : uA c (fun p => toAdeles S0 (q p)) = rationalToAdelicGL₃ (uX c (of fun a b => q (a, b))) :=
  Prod.ext (map_unipotentOfMatrix (toSemilocalRing F S0) _).symm (map_unipotentOfMatrix (toFiniteAdelesAway F S0) _).symm
theorem adelicUnipotent_mem_radical₂ (X : ι × ι → AA F S0) : uA c X ∈ adelicUnipotentRadicalGL F S0 ι (wc c) := mem_adelicRadicalGL_iff.2 ⟨rad_wc_uX_val _, rad_wc_uX_val _⟩
def ent (u : AdelicGL F S0 ι) : ι × ι → AA F S0 := fun p => (u.1.val p.1 p.2, u.2.val p.1 p.2)
theorem adelicUnipotent_entries {u : AdelicGL F S0 ι} (h : u ∈ adelicUnipotentRadicalGL F S0 ι (wc c)) : uA c (ent u) = u :=
  Prod.ext (uX_val_eq_self_of_rad (mem_adelicRadicalGL_iff.1 h).1) (uX_val_eq_self_of_rad (mem_adelicRadicalGL_iff.1 h).2)
theorem cocpt_L (c : ι) : ∃ K : Set (AdelicGL F S0 ι), IsCompact K ∧ ∀ u ∈ adelicUnipotentRadicalGL F S0 ι (wc c),
    ∃ γ : GL ι F, rationalToAdelicGL₃ γ ∈ adelicUnipotentRadicalGL F S0 ι (wc c) ∧ rationalToAdelicGL₃ γ * u ∈ K := by
  obtain ⟨C, c1, -, -, c3⟩ := WhittakerFunctionals.cocompact_A (F := F) (S0 := S0)
  choose q hq using c3
  refine ⟨_, (isCompact_univ_pi fun _ : ι × ι => c1).image (continuous_adelicUnipotent₂ (c := c)), fun u hu =>
    ⟨uX c (of fun a b => q (ent u (a, b))), ?_, (fun p => toAdeles S0 (q (ent u p))) + ent u, fun p _ => ?_, ?_⟩⟩
  · rw [← adelicUnipotent_rational₂ (c := c) fun p => q (ent u p)]; exact adelicUnipotent_mem_radical₂ _
  · rw [Pi.add_apply, add_comm]; exact hq _
  · rw [adelicUnipotent_add₂, adelicUnipotent_entries hu, adelicUnipotent_rational₂ (c := c) fun p => q (ent u p)]
theorem exists_quotientMeasure_radicalGL (c : ι) : ∃ ν E, IsQ ((ΓL F S0 ι).subgroupOf (G1 F S0 ι))
    ((adelicUnipotentRadicalGL F S0 ι (wc c)).subgroupOf (G1 F S0 ι)) ν E := by
  obtain ⟨K1, k1, h1⟩ := cocpt_L (F := F) (S0 := S0) c
  refine WhittakerFunctionals.exists_quotient_measure_of_cocompact ((((isClosed_adelicRadicalGL (wc c)).preimage continuous_subtype_val).isClosedEmbedding_subtypeVal).isCompact_preimage
    (isClosed_normOneAdelicGL.isClosedEmbedding_subtypeVal.isCompact_preimage k1)) fun u => ?_
  obtain ⟨γ, p1, p2⟩ := h1 u.1.1 u.2
  exact ⟨⟨⟨_, adelicRadicalGL_le_normOne _ p1⟩, p1⟩, mem_ΓL.2 ⟨γ, rfl⟩, p2⟩
theorem reduce_L (c : ι) {K W : Set (AdelicGL F S0 ι)} (hK : IsCompact K) (hKN : K ⊆ adelicUnipotentRadicalGL F S0 ι (wc c))
    (hW : W ∈ 𝓝 1) : ∃ S : Set (AdelicGL F S0 ι), IsCompact S ∧ (∀ Y ∈ S, Y ∈ adelicUnipotentRadicalGL F S0 ι (wc c) ∧ Y ∈ ArchimedeanSubgroupGL ι F S0) ∧
      ∀ u ∈ K, ∃ η ∈ ΓL F S0 ι, η ∈ adelicUnipotentRadicalGL F S0 ι (wc c) ∧ ∃ Y ∈ S, ∃ w ∈ W, w ∈ adelicUnipotentRadicalGL F S0 ι (wc c) ∧ pI w.1 = 1 ∧
        u = η * Y * w := by
  have h1 : uA c ⁻¹' W ∈ 𝓝 (0 : ι × ι → AA F S0) :=
    continuous_adelicUnipotent₂.continuousAt.preimage_mem_nhds (by rwa [adelicUnipotent_zero])
  rw [nhds_pi] at h1
  obtain ⟨I, N, hN, hI⟩ := Filter.mem_pi'.1 h1
  choose B hB0 hB using fun p : ι × ι => approx_cpt (hN p) (hK.image (f := fun u => ent u p)
    (((gl_entry_cont _ _).comp continuous_fst).prodMk ((gl_entry_cont _ _).comp continuous_snd)))
  refine ⟨(fun x p => adeleOfInfinitePart (x p)) '' (Set.univ.pi fun p => Metric.closedBall 0 (B p)) |>.image (uA c),
    ((isCompact_univ_pi fun p => isCompact_closedBall _ _).image (by unfold adeleOfInfinitePart; fun_prop)).image continuous_adelicUnipotent₂, ?_,
    fun u hu => ?_⟩
  · rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
    exact ⟨adelicUnipotent_mem_radical₂ _, (map_unipotentOfMatrix _ _).trans unipotentOfMatrix_zero, unipotentOfMatrix_zero⟩
  choose q hq1 hq2 using fun p => hB p _ ⟨u, hu, rfl⟩
  refine ⟨_, mem_ΓL.2 ⟨_, (adelicUnipotent_rational₂ (c := c) q).symm⟩, adelicUnipotent_mem_radical₂ _, _,
    ⟨_, ⟨fun p => (ent u p - toAdeles S0 (q p)).1.1, fun p _ => mem_closedBall_zero_iff.2 (hq2 p), rfl⟩, rfl⟩,
    uA c fun p => adeleFinitePart (ent u p - toAdeles S0 (q p)), hI fun p _ => hq1 p, adelicUnipotent_mem_radical₂ _, (map_unipotentOfMatrix _ _).trans unipotentOfMatrix_zero, ?_⟩
  rw [← adelicUnipotent_add₂, ← adelicUnipotent_add₂, ← adelicUnipotent_entries (hKN hu), adelicUnipotent_entries (hKN hu)]
  refine (adelicUnipotent_entries (hKN hu)).symm.trans (congrArg _ (funext fun p => ?_))
  simp only [Pi.add_apply, add_assoc, inf_add_fin]; abel
abbrev ArchimedeanMatrixEntries (F : Type) [Field F] (ι : Type) := InfinitePlace F → ι → ι → ℝ
def matL (g : AdelicGL F S0 ι) : ArchimedeanMatrixEntries F ι := fun w i j => (g.1.val i j).1 w
theorem continuous_archimedeanEntries : Continuous (matL : AdelicGL F S0 ι → _) :=
  continuous_pi fun w => continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply w).comp (continuous_fst.comp ((gl_entry_cont i j).comp continuous_fst))
def mL (A B : ArchimedeanMatrixEntries F ι) : ArchimedeanMatrixEntries F ι := fun w => (of (A w) * of (B w) : Matrix _ _ ℝ)
theorem archimedeanEntries_mul (g g' : AdelicGL F S0 ι) : matL (g * g') = mL (matL g) (matL g') := by
  funext w i j
  simp [matL, mL, Matrix.mul_apply, Prod.fst_sum]
theorem norm_archimedeanEntriesMul_le (A B : ArchimedeanMatrixEntries F ι) : ‖mL A B‖ ≤ Fintype.card ι * (‖A‖ * ‖B‖) :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => (mnorm_mul_le (of (A w)) (of (B w))).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (norm_le_pi_norm A w) (norm_le_pi_norm B w)
      (mnorm_nonneg' _) (norm_nonneg _)) (by positivity))
theorem archimedeanEntriesMul_sub_left (A A' B : ArchimedeanMatrixEntries F ι) : mL (A - A') B = mL A B - mL A' B :=
  funext fun w => Matrix.sub_mul (of (A w)) (of (A' w)) (of (B w))
theorem archimedeanEntriesMul_sub_right (A B B' : ArchimedeanMatrixEntries F ι) : mL A (B - B') = mL A B - mL A B' :=
  funext fun w => Matrix.mul_sub (of (A w)) (of (B w)) (of (B' w))
def lL (A : ArchimedeanMatrixEntries F ι) : ArchimedeanMatrixEntries F ι →L[ℝ] ArchimedeanMatrixEntries F ι := LinearMap.mkContinuous
  { toFun := mL A
    map_add' := fun B B' => funext fun w => Matrix.mul_add (of (A w)) (of (B w)) (of (B' w))
    map_smul' := fun c B => funext fun w => Matrix.mul_smul (of (A w)) c (of (B w)) } (Fintype.card ι * ‖A‖)
  fun B => (norm_archimedeanEntriesMul_le A B).trans_eq (mul_assoc _ _ _).symm
theorem norm_archimedeanEntriesMulLeft_le (A : ArchimedeanMatrixEntries F ι) : ‖lL A‖ ≤ Fintype.card ι * ‖A‖ := LinearMap.mkContinuous_norm_le _ (by positivity) _
def d1 (g : AdelicGL F S0 ι) : ℝ := ‖matL g - matL (1 : AdelicGL F S0 ι)‖
def dL (g : AdelicGL F S0 ι) : ℝ := max (d1 g) (d1 g⁻¹)
theorem d1_conj (c g : AdelicGL F S0 ι) :
    d1 (c⁻¹ * g * c) ≤ Fintype.card ι * (Fintype.card ι * (‖matL c⁻¹‖ * d1 g) * ‖matL c‖) := by
  have : matL (c⁻¹ * g * c) - matL (1 : AdelicGL F S0 ι) =
      mL (mL (matL c⁻¹) (matL g - matL (1 : AdelicGL F S0 ι))) (matL c) := by
    rw [archimedeanEntriesMul_sub_right, archimedeanEntriesMul_sub_left, ← archimedeanEntries_mul, ← archimedeanEntries_mul, ← archimedeanEntries_mul, ← archimedeanEntries_mul]; simp
  rw [d1, this]
  exact (norm_archimedeanEntriesMul_le _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_archimedeanEntriesMul_le _ _) (norm_nonneg _))
    (by positivity))
theorem step_archimedeanEntries_eq_mul (g x : AdelicGL F S0 ι) : st (lL (matL g - matL (1 : AdelicGL F S0 ι))) (matL x) = matL (g * x) := by
  show matL x + mL _ _ = _
  rw [archimedeanEntriesMul_sub_left, ← archimedeanEntries_mul, ← archimedeanEntries_mul, one_mul]; abel
theorem near_L {V : Set (AdelicGL F S0 ι)} (hV : V ∈ 𝓝 1) : ∃ δ > (0 : ℝ), ∀ y ∈ ArchimedeanSubgroupGL ι F S0, dL y⁻¹ ≤ δ → y ∈ V := by
  let 𝓕 : Filter (AdelicGL F S0 ι) := comap dL (𝓝 0) ⊓ 𝓟 (ArchimedeanSubgroupGL ι F S0)
  have k : ∀ f : AdelicGL F S0 ι → AdelicGL F S0 ι, (∀ y, d1 (f y) ≤ dL y) → (∀ y ∈ ArchimedeanSubgroupGL ι F S0, f y ∈ ArchimedeanSubgroupGL ι F S0) →
      Tendsto (fun y => (f y).1.val) 𝓕 (𝓝 1) := fun f h1 h2 => by
    have t0 : Tendsto (fun y => matL (f y)) 𝓕 (𝓝 (matL (1 : AdelicGL F S0 ι))) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) h1
        (tendsto_comap.mono_left inf_le_left))
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (Prod.tendsto_iff _ _).2
      ⟨tendsto_pi_nhds.2 fun w => ?_, ?_⟩
    · exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t0 w) i) j
    · refine tendsto_const_nhds.congr' (mem_inf_of_right fun y hy => ?_)
      have := congrArg (fun g : GL ι _ => g.val i j) (mem_archimedeanSubgroupGL_iff.1 (h2 y hy)).1
      refine Eq.trans ?_ this.symm
      simp only [Units.val_one, one_apply]; split_ifs <;> rfl
  have t : Tendsto id 𝓕 (𝓝 (1 : AdelicGL F S0 ι)) := by
    refine (Prod.tendsto_iff _ _).2 ⟨gl_closedEmb.isInducing.tendsto_nhds_iff.2 ((Prod.tendsto_iff _ _).2
      ⟨k id (fun _ => le_max_left _ _) fun _ h => h, k (·⁻¹) (fun _ => le_max_right _ _) fun _ h => inv_mem h⟩), ?_⟩
    exact tendsto_const_nhds.congr' (mem_inf_of_right fun y hy => (mem_archimedeanSubgroupGL_iff.1 hy).2.symm)
  obtain ⟨U, hU, h⟩ := mem_comap.1 (mem_inf_principal.1 (t hV))
  obtain ⟨δ, d0, hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  refine ⟨δ, d0, fun y hy hd => h (hδ ?_) hy⟩
  have : 0 ≤ dL y := le_max_of_le_left (norm_nonneg _)
  rw [mem_closedBall_zero_iff, Real.norm_of_nonneg this]
  rwa [dL, inv_inv, max_comm] at hd
theorem isArchimedeanDiagonal_inv_val {t : ι → ℝ} {a : AdelicGL F S0 ι} (h : IsArchimedeanDiagonal t a) :
    (a.1⁻¹).val = diagonal fun i => ((fun _ => Real.exp (-t i)), 1) :=
  Units.inv_eq_of_mul_eq_one_right (by
    rw [h.2, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
    exact Prod.ext (funext fun w => by simp [← Real.exp_add]) (mul_one _))
theorem mem_archimedeanSubgroupGL_of_isArchimedeanDiagonal {t : ι → ℝ} {a : AdelicGL F S0 ι} (h : IsArchimedeanDiagonal t a) : a ∈ ArchimedeanSubgroupGL ι F S0 := ⟨Units.ext (by
  show a.1.val.map (RingHom.snd _ _) = 1
  rw [h.2, diagonal_map (map_zero _)]; exact diagonal_one), h.1⟩
theorem contract_L {τ : ι → ℝ} {d : AdelicGL F S0 ι} (h : IsArchimedeanDiagonal τ d) {wt} {Y : AdelicGL F S0 ι} (hY : Y ∈ adelicUnipotentRadicalGL F S0 ι wt)
    {s : ℝ} (hs : ∀ x y, wt y < wt x → s ≤ τ x - τ y) : d1 (d⁻¹ * Y * d) ≤ Real.exp (-s) * ‖matL Y‖ := by
  have p : 0 ≤ Real.exp (-s) * ‖matL Y‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg p).2 fun w => (pi_norm_le_iff_of_nonneg p).2 fun x =>
    (pi_norm_le_iff_of_nonneg p).2 fun y => ?_
  show ‖(((d.1⁻¹).val * Y.1.val * d.1.val) x y).1 w - ((1 : Matrix ι ι (RR F S0)) x y).1 w‖ ≤ _
  rw [isArchimedeanDiagonal_inv_val h, h.2, mul_diagonal, diagonal_mul]
  show ‖Real.exp (-τ x) * (Y.1.val x y).1 w * Real.exp (τ y) - _‖ ≤ _
  by_cases hxy : wt y < wt x
  · rw [one_apply_ne (fun e => by simp [e] at hxy), Prod.fst_zero, Pi.zero_apply, sub_zero, mul_right_comm,
      ← Real.exp_add, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith [hs x y hxy])) ((norm_le_pi_norm (matL Y w x) y).trans
      ((norm_le_pi_norm (matL Y w) x).trans (norm_le_pi_norm (matL Y) w))) (norm_nonneg _) (Real.exp_pos _).le
  · rw [(mem_adelicRadicalGL_iff.1 hY).1 x y (not_lt.1 hxy), one_apply]
    split_ifs with e
    · subst e; simpa [← Real.exp_add] using p
    · simpa using p
theorem conj_U {υ Y : AdelicGL F S0 ι} (h : ∀ i j, j ≤ i → υ.1.val i j = (1 : Matrix ι ι _) i j ∧
    υ.2.val i j = (1 : Matrix ι ι _) i j) : υ ∈ G1 F S0 ι ∧ (Y ∈ adelicUnipotentRadicalGL F S0 ι (wc c) →
      υ⁻¹ * Y * υ ∈ adelicUnipotentRadicalGL F S0 ι (wc c)) := by
  let wt : ι → ℤ := fun a => -((Finset.univ.filter (· < a)).card : ℤ)
  have m : ∀ a b, wt a ≤ wt b ↔ b ≤ a := fun a b => by
    refine ⟨fun e => le_of_not_gt fun l => ?_, fun e => ?_⟩
    · have : (Finset.univ.filter (· < a)).card < (Finset.univ.filter (· < b)).card :=
        Finset.card_lt_card ⟨fun x hx => by simpa using (by simpa using hx : x < a).trans l,
          fun hs => by simpa using hs (show a ∈ Finset.univ.filter (· < b) by simpa using l)⟩
      simp only [wt] at e; omega
    · have : (Finset.univ.filter (· < b)).card ≤ (Finset.univ.filter (· < a)).card :=
        Finset.card_le_card fun x hx => by simpa using (by simpa using hx : x < b).trans_le e
      simp only [wt]; omega
  have hu : υ ∈ adelicUnipotentRadicalGL F S0 ι wt := mem_adelicRadicalGL_iff.2 ⟨fun a b e => (h a b ((m a b).1 e)).1, fun a b e => (h a b ((m a b).1 e)).2⟩
  have k : ∀ {A : Type} [CommRing A] {x : Matrix ι ι A}, Rad wt x → ∀ a b, wc c a < wc c b → x a b = 0 :=
    fun hx a b e => by
      have l := (wc_lt_wc_iff.1 e).1.trans_lt (wc_lt_wc_iff.1 e).2
      rw [hx a b ((m a b).2 l.le), one_apply_ne l.ne']
  obtain ⟨a1, a2⟩ := mem_adelicRadicalGL_iff.1 hu
  obtain ⟨b1, b2⟩ := mem_adelicRadicalGL_iff.1 (inv_mem hu)
  exact ⟨adelicRadicalGL_le_normOne _ hu, fun hY => mem_adelicRadicalGL_iff.2
    ⟨ConstantTermBlocks.SymplecticTransfer.Rad.conj_par (mem_adelicRadicalGL_iff.1 hY).1 (k a1) (k b1) υ.1.inv_mul,
      ConstantTermBlocks.SymplecticTransfer.Rad.conj_par (mem_adelicRadicalGL_iff.1 hY).2 (k a2) (k b2) υ.2.inv_mul⟩⟩
end LocalHarmonicAnalysis.CuspFormDecay
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.CuspFormDecay
open SymplecticTransfer AdelicSymplecticBasics EisensteinContinuation.K EisensteinContinuation.C AdelicThetaCover
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {n : ℕ}
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
def rG {A : Type} [CommRing A] (e : Fin n ≃o ι) : GL ι A →* GL (Fin n) A :=
  Units.map (reindexAlgEquiv ℤ A e.toEquiv.symm).toRingEquiv.toMonoidHom
theorem reindexGL_val₃ {A : Type} [CommRing A] (e : Fin n ≃o ι) (g : GL ι A) (a b) : (rG e g).val a b = g.val (e a) (e b) := rfl
theorem continuous_reindexGL₄ {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] (e : Fin n ≃o ι) :
    Continuous (rG (A := A) e) := cont_gl (fun a b => gl_entry_cont _ _) fun a b => gl_inv_entry_cont _ _
theorem reindexGL_injective {A : Type} [CommRing A] (e : Fin n ≃o ι) : Function.Injective (rG (A := A) e) := fun g h k =>
  Units.ext (Matrix.ext fun a b => by
    simpa [reindexGL_val₃] using congrArg (fun g : GL (Fin n) A => g.val (e.symm a) (e.symm b)) k)
def toG (e : Fin n ≃o ι) : AdelicGL F S0 ι →* GA F S0 n := adelicSiegelLeviHom.comp ((rG e).prodMap (rG e))
theorem toSiegelLevi_eq (e : Fin n ≃o ι) (g : AdelicGL F S0 ι) : toG e g = mA (rG e g.1, rG e g.2) := rfl
theorem continuous_toSiegelLevi (e : Fin n ≃o ι) : Continuous (toG (F := F) (S0 := S0) e) :=
  E4.continuous_adelicSiegelLevi.comp ((continuous_reindexGL₄ e).prodMap (continuous_reindexGL₄ e))
theorem toSiegelLevi_rational (e : Fin n ≃o ι) (γ : GL ι F) : toG e (rationalToAdelicGL₃ γ : AdelicGL F S0 ι) = ιG S0 (mS (rG e γ)) := by
  rw [← mA_ratGL_eq_siegelLevi]; rfl
theorem isArchimedeanDiagonal_reindexGL (e : Fin n ≃o ι) {τ : ι → ℝ} {d : AdelicGL F S0 ι} (h : IsArchimedeanDiagonal τ d) :
    IsArchimedeanDiagonal (τ ∘ e) ((rG e d.1, rG e d.2) : AdelicGL F S0 (Fin n)) :=
  ⟨by simp [h.1], Matrix.ext fun a b => by simp [reindexGL_val₃, h.2, diagonal_apply]⟩
def hL (e : Fin n ≃o ι) (g : AdelicGL F S0 ι) : ℝ := 1 + htA (toG e g)
theorem one_le_heightGL (e : Fin n ≃o ι) (g : AdelicGL F S0 ι) : 1 ≤ hL e g := le_add_of_nonneg_right (ht_nonneg _)
theorem count_L (e : Fin n ≃o ι) {Ω : Set (G1 F S0 ι)} (hΩ : IsCompact Ω) : ∃ C r : ℝ, ∀ g x : G1 F S0 ι,
    {γ : (ΓL F S0 ι).subgroupOf (G1 F S0 ι) | g⁻¹ * γ.1 * x ∈ Ω}.Finite ∧
    ({γ : (ΓL F S0 ι).subgroupOf (G1 F S0 ι) | g⁻¹ * γ.1 * x ∈ Ω}.ncard : ℝ) ≤ C * hL e g.1 ^ r := by
  obtain ⟨C, r, h⟩ := tCount F S0 n _ (hΩ.image ((continuous_toSiegelLevi e).comp continuous_subtype_val))
  refine ⟨C, r, fun g x => ?_⟩
  obtain ⟨h1, h2⟩ := h (toG e g.1) (toG e x.1)
  choose f hf using fun γ : (ΓL F S0 ι).subgroupOf (G1 F S0 ι) => mem_ΓL.1 γ.2
  have inj : Function.Injective fun γ => mS (rG e (f γ)) := fun a b k =>
    Subtype.ext (Subtype.ext ((hf a).symm.trans ((congrArg rationalToAdelicGL₃ (reindexGL_injective e (siegelLevi_injective k))).trans (hf b))))
  have m : Set.MapsTo (fun γ => mS (rG e (f γ))) {γ : (ΓL F S0 ι).subgroupOf (G1 F S0 ι) | g⁻¹ * γ.1 * x ∈ Ω}
      {γ : Sp n F | (toG e g.1)⁻¹ * ιG S0 γ * toG e x.1 ∈ (toG e ∘ Subtype.val) '' Ω} := fun γ hγ =>
    ⟨_, hγ, by simp [← toSiegelLevi_rational, hf]⟩
  exact ⟨h1.of_injOn m inj.injOn, le_trans (Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn _ m inj.injOn h1)) h2⟩
theorem l2ModL (e : Fin n ≃o ι) (m : GeneralLinearMeasureData F S0 ι) {φ : G1 F S0 ι → ℂ}
    (hφ : φ ∈ C2 ((ΓL F S0 ι).subgroupOf (G1 F S0 ι)) (𝒩L F S0 ι) m.μ m.D) {Ω : Set (G1 F S0 ι)} (hΩ : IsCompact Ω) :
    ∃ C r : ℝ, ∀ g, ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ∂m.μ ≤ ENNReal.ofReal (C * hL e g.1 ^ r) := by
  have := m.haar
  obtain ⟨C, r, h⟩ := count_L e hΩ
  exact lintegral_local_le_height_pow_of_memL2 m.fd hφ.1 hφ.2.1 hφ.2.2.1 (ht := fun g => hL e g.1) (fun g => one_le_heightGL _ _) hΩ h
theorem sieg_L [NeZero n] (e : Fin n ≃o ι) {ω Ω : Set (AdelicGL F S0 ι)} (hω : IsCompact ω) (hΩ : IsCompact Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ τ d H, IsArchimedeanDiagonal τ d → (∀ i, |τ i| ≤ H) →
      hL e (υ * d * k) ≤ B * Real.exp H ^ Fintype.card (InfinitePlace F) := by
  obtain ⟨C1, b1⟩ := htA_bdd (hω.image (continuous_toSiegelLevi e))
  obtain ⟨C2, b2⟩ := htA_bdd (hΩ.image (continuous_toSiegelLevi e))
  set A : ℝ := (2 * n) ^ Fintype.card (InfinitePlace F)
  refine ⟨1 + A * (A * |C1|) * |C2|, by positivity, fun υ hυ k hk τ d H hd hH => ?_⟩
  set X := Real.exp H ^ Fintype.card (InfinitePlace F)
  have X1 : 1 ≤ X := one_le_pow₀ (Real.one_le_exp ((abs_nonneg _).trans (hH (e ⟨0, NeZero.pos n⟩))))
  have e3 : htA (toG e d) ≤ X := ad_ht (isArchimedeanDiagonal_reindexGL e hd) fun y => by
    rcases y with y | y
    exacts [(abs_le.1 (hH _)).2, neg_le.1 (abs_le.1 (hH _)).1]
  have e4 : htA (toG e υ * toG e d * toG e k) ≤ A * (A * (|C1| * X) * |C2|) := (htA_mul _ _).trans (by
    have := (htA_mul (toG e υ) (toG e d)).trans (mul_le_mul_of_nonneg_left (mul_le_mul
      ((b1 _ ⟨υ, hυ, rfl⟩).trans (le_abs_self _)) e3 (htA_pos _).le (abs_nonneg _)) (by positivity))
    exact mul_le_mul_of_nonneg_left (mul_le_mul this ((b2 _ ⟨k, hk, rfl⟩).trans (le_abs_self _)) (htA_pos _).le
      (by positivity)) (by positivity))
  rw [hL, map_mul, map_mul]
  have : 0 ≤ A * (A * |C1|) * |C2| := by positivity
  nlinarith
open IteratedFiniteDifferences in
theorem comb [NeZero n] (e : Fin n ≃o ι) {τ : ι → ℝ} {x D : ℝ} (x0 : 0 ≤ x) (D0 : 0 ≤ D)
    (ht : ∀ i j, i ⋖ j → -x ≤ τ i - τ j) (hD : |∑ i, τ i| ≤ D) : (∀ i, |τ i| ≤ D + n * (2 * n * x)) ∨
    ∃ c : ι, (∃ b, c < b) ∧ ∃ s, 0 ≤ s ∧ (∀ i, |τ i| ≤ D + n * (2 * n * x) + n * s) ∧
      ∀ a b, a ≤ c → c < b → s ≤ τ a - τ b := by
  let β := β0 (⟨0, NeZero.pos n⟩ : Fin n)
  have nx : 0 ≤ n * x := by positivity
  have hlo : ∀ a b, Adj β a b → -x ≤ τ (e a) - τ (e b) := fun a b h =>
    ht _ _ ((apply_covBy_apply_iff e).2 ⟨by have := h.1; rw [Fin.lt_def]; omega, fun z h1 h2 => by
      have := h.1; rw [Fin.lt_def] at h1 h2; omega⟩)
  have hsum (i) : |∑ b : β.B i, τ (e b.1)| ≤ D := by
    rw [← Finset.sum_subtype (p := fun a => β.blk a = i) Finset.univ
      (fun a => ⟨fun _ => Subsingleton.elim (α := Fin 1) _ _, fun _ => Finset.mem_univ _⟩) fun a => τ (e a)]
    exact (congrArg _ (e.toEquiv.sum_comp τ)).trans_le hD
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  by_cases hcase : ∀ a b, Adj β a b → τ (e a) - τ (e b) ≤ 2 * n * x
  · have := abs_le_of (t := fun a => τ (e a)) (by positivity) D0
      (fun a b h => abs_le.2 ⟨by nlinarith [hlo a b h], hcase a b h⟩) hsum
    exact .inl fun i => by simpa using this (e.symm i)
  · push Not at hcase
    obtain ⟨a0, b0, h0, h0'⟩ := hcase
    obtain ⟨⟨y, y'⟩, hy, hmax⟩ := Set.exists_max_image {p : Fin n × Fin n | Adj β p.1 p.2}
      (fun p => τ (e p.1) - τ (e p.2)) (Set.toFinite _) ⟨(a0, b0), h0⟩
    have h4 : 2 * n * x < τ (e y) - τ (e y') := h0'.trans_le (hmax (a0, b0) h0)
    refine .inr ⟨e y, ⟨e y', e.strictMono (by have : (y : ℕ) + 1 = y' := hy.1; rw [Fin.lt_def]; omega)⟩,
      τ (e y) - τ (e y') - 2 * n * x, by linarith, fun i => ?_, fun a b p1 p2 => ?_⟩
    · have := abs_le_of (t := fun a => τ (e a)) (T := τ (e y) - τ (e y')) (by linarith) D0
        (fun a b h => abs_le.2 ⟨by nlinarith [hlo a b h], hmax (a, b) h⟩) hsum (e.symm i)
      simp only [OrderIso.apply_symm_apply] at this
      linarith
    · simpa using reg_ge (t := fun a => τ (e a)) x0 hlo hy (e.symm a) (e.symm b)
        ⟨rfl, e.symm_apply_le.2 p1, e.lt_symm_apply.2 p2⟩
theorem det_U {A : Type} [CommRing A] {x : Matrix ι ι A} (h : ∀ i j, j ≤ i → x i j = (1 : Matrix ι ι A) i j) :
    x.det = 1 := by
  rw [det_of_isUpperTriangular fun a b (l : b < a) => by rw [h a b l.le, one_apply_ne l.ne']]
  exact Finset.prod_eq_one fun a _ => by rw [h a a le_rfl, one_apply_eq]
def IsAdelicGLTestFunction (α : AdelicGL F S0 ι → ℂ) : Prop := Continuous α ∧ HasCompactSupport α ∧
  (∃ (a : ArchimedeanMatrixEntries F ι → ℂ) (b : AdelicGL F S0 ι → ℂ) (C : ℝ), ContDiff ℝ (⊤ : ℕ∞) a ∧ (∀ g, ‖b g‖ ≤ C) ∧
    ∀ y ∈ ArchimedeanSubgroupGL ι F S0, ∀ g, α (y * g) = a (matL (y * g)) * b g) ∧
  ∀ᶠ y in 𝓝 (1 : AdelicGL F S0 ι), pI y.1 = 1 → ∀ z, α (y⁻¹ * z) = α z
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
theorem smoothKernel_of_isAdelicGLTestFunction {α : AdelicGL F S0 ι → ℂ} (h : IsAdelicGLTestFunction α) {j : H →* AdelicGL F S0 ι} (hj : IsClosedEmbedding j) :
    Ker (ArchimedeanMatrixEntries F ι) ((ArchimedeanSubgroupGL ι F S0).comap j) (fun g => dL (j g)) fun g => α (j g) := by
  obtain ⟨ac, as, ⟨a, b, C, ha, hb, e⟩, -⟩ := h
  refine ⟨ac.comp hj.continuous, as.comp_isClosedEmbedding hj, fun V hV => ?_, fun g => matL (j g),
    fun g => lL (matL (j g) - matL (1 : AdelicGL F S0 ι)), Fintype.card ι, C, a, fun g => b (j g),
    continuous_archimedeanEntries.comp hj.continuous, by positivity, fun g x => by simp only [step_archimedeanEntries_eq_mul, map_mul],
    fun g => (norm_archimedeanEntriesMulLeft_le _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)), ha, fun g => hb _,
    fun y hy g => by simp only [map_mul, e _ hy]⟩
  rw [hj.isInducing.nhds_eq_comap, map_one] at hV
  obtain ⟨U, hU, h⟩ := mem_comap.1 hV
  obtain ⟨δ, d0, hδ⟩ := near_L hU
  exact ⟨δ, d0, fun y hy hd => h (hδ _ hy (by simpa using hd))⟩
theorem conj_unif' {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K W : Set G}
    (hK : IsCompact K) (hW : W ∈ 𝓝 1) : ∀ᶠ w in 𝓝 (1 : G), ∀ ω ∈ K, ω⁻¹ * w * ω ∈ W :=
  hK.eventually_forall_of_forall_eventually (P := fun w ω => ω⁻¹ * w * ω ∈ W) fun ω _ =>
    (show Continuous fun p : G × G => p.2⁻¹ * p.1 * p.2 by fun_prop).continuousAt.eventually
      (by simpa using hW)
theorem convolution_cuspForm_rapid_decay_GL [NeZero n] (e : Fin n ≃o ι) (e2 : E2Siegel F S0) (i : G1 F S0 ι →* H) (hi : Continuous i)
    {j : H →* AdelicGL F S0 ι} (hj : IsClosedEmbedding j) (hij : ∀ g, j (i g) = g.1) {μ : Measure H} [μ.IsHaarMeasure]
    {φ : H → ℂ} (hc : Continuous φ) (hΓ : ∀ γ ∈ (ΓL F S0 ι).subgroupOf (G1 F S0 ι), ∀ x, φ (i γ * x) = φ x)
    (h0 : ∀ U ∈ 𝒩L F S0 ι, ∀ ν E, IsQ ((ΓL F S0 ι).subgroupOf (G1 F S0 ι)) U ν E → ∀ x,
      ∫ u in E, φ (i u.1 * x) ∂ν = 0)
    (hM : ∀ Ω, IsCompact Ω → ∃ C r : ℝ, ∀ g, ∫⁻ x in Ω, ‖φ (i g * x)‖ₑ ∂μ ≤ ENNReal.ofReal (C * hL e g.1 ^ r))
    {α : AdelicGL F S0 ι → ℂ} (hα : IsAdelicGLTestFunction α) (N : ℕ) :
    ∃ B, ∀ g : G1 F S0 ι, ∃ γ, ‖cv μ (fun x => α (j x)) φ (i g)‖ * hL e (rationalToAdelicGL₃ γ * g.1) ^ N ≤ B := by
  obtain ⟨ω, Ω, c, hω, hΩ, hU, hS⟩ := e2 ι
  obtain ⟨D, D0, hD⟩ := IteratedFiniteDifferences.sum_bd hΩ
  obtain ⟨K2, hK2, Hc⟩ := core (μ := μ) (smoothKernel_of_isAdelicGLTestFunction hα hj) i hi
  obtain ⟨C, r, hC⟩ := hM K2 hK2
  obtain ⟨B1, B10, hB1⟩ := sieg_L e hω hΩ
  set D' := D + n * (2 * n * |c|)
  set p := Fintype.card (InfinitePlace F)
  obtain ⟨J, hJ⟩ := exists_nat_ge (((n * p : ℕ) : ℝ) * (|r| + N))
  obtain ⟨B, B0, Hc⟩ := Hc J
  have Hg := fun g => Hc φ hc g _ (mul_nonneg (abs_nonneg C) (Real.rpow_nonneg (zero_le_one.trans (one_le_heightGL e g.1)) _))
    ((hC g).trans (ofReal_mono (one_le_heightGL _ _)))
  have key : ∀ c0 : ι, (∃ b, c0 < b) → ∃ B', ∀ g : G1 F S0 ι, ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ τ d s, IsArchimedeanDiagonal τ d → g.1 = υ * d * k →
      0 ≤ s → (∀ i, |τ i| ≤ D' + n * s) → (∀ a b, a ≤ c0 → c0 < b → s ≤ τ a - τ b) →
      ‖cv μ (fun x => α (j x)) φ (i g)‖ * hL e g.1 ^ N ≤ B' := fun c0 hc0 => by
    obtain ⟨ν, E, q⟩ := exists_quotientMeasure_radicalGL (F := F) (S0 := S0) c0
    obtain ⟨K, hK, hEK⟩ := q.2.2.2
    obtain ⟨S, hS, hSN, hred⟩ := reduce_L c0 (hK.image (continuous_subtype_val.comp continuous_subtype_val))
      (by rintro _ ⟨u, -, rfl⟩; exact u.2) (conj_unif' hω (conj_unif' hΩ hα.2.2.2))
    obtain ⟨R0, hR0⟩ := (hω.prod (hS.union hS.inv)).exists_bound_of_continuousOn
      (f := fun p => matL (p.1⁻¹ * p.2 * p.1)) (continuous_archimedeanEntries.comp (by fun_prop)).continuousOn
    obtain ⟨R1, hR1⟩ := (hΩ.union hΩ.inv).exists_bound_of_continuousOn continuous_archimedeanEntries.continuousOn
    set c3 : ℝ := Fintype.card ι * (Fintype.card ι * (|R1| * |R0|) * |R1|) with hc3
    refine ⟨_, fun g υ hυ k hk τ d s hd eg s0 hH hs => arith (t := 1) (a := Real.exp s) (c3 := c3) (c := n * p)
      (J := J + 1) (B1 := B1 * Real.exp D' ^ p) one_pos (Real.one_le_exp s0) (one_le_heightGL _ _) ?_ B0 (by positivity)
      (abs_nonneg _) (abs_nonneg _) (by push_cast at hJ ⊢; linarith) ((Hg g).2 _ _ ν E {Y | Y.1.1 ∈ S} _ q
        (by positivity) hΓ (h0 _ ⟨c0, hc0, rfl⟩ ν E q) (fun Y hY => ⟨?_, ?_⟩) fun u hu => ?_)⟩
    · rw [eg]
      refine (hB1 υ hυ k hk τ d _ hd hH).trans_eq ?_
      rw [Real.exp_add, Real.exp_nat_mul, mul_pow, ← pow_mul, mul_assoc]
    · rw [Subgroup.mem_comap, hij]; exact conj_mem_RL (hSN _ hY).2 _
    · have k1 : ∀ Z ∈ S ∪ S⁻¹, Z ∈ adelicUnipotentRadicalGL F S0 ι (wc c0) → d1 (g.1⁻¹ * Z * g.1) ≤ c3 / Real.exp s := fun Z h1 h2 => by
        have b0 := (contract_L hd ((conj_U (hU υ hυ)).2 h2) fun x y h => hs x y (wc_lt_wc_iff.1 h).1 (wc_lt_wc_iff.1 h).2).trans
          (mul_le_mul_of_nonneg_left ((hR0 (υ, Z) ⟨hυ, h1⟩).trans (le_abs_self _)) (Real.exp_pos _).le)
        have b1 := (hR1 k (.inl hk)).trans (le_abs_self _)
        have b2 := (hR1 k⁻¹ (.inr (by simpa using hk))).trans (le_abs_self _)
        have : 0 ≤ d1 (d⁻¹ * (υ⁻¹ * Z * υ) * d) := norm_nonneg _
        rw [show g.1⁻¹ * Z * g.1 = k⁻¹ * (d⁻¹ * (υ⁻¹ * Z * υ) * d) * k by rw [eg]; group]
        calc _ ≤ _ := d1_conj k _
          _ ≤ Fintype.card ι * (Fintype.card ι * (|R1| * (Real.exp (-s) * |R0|)) * |R1|) := by gcongr
          _ = _ := by rw [hc3, Real.exp_neg]; ring
      simp only [map_inv, hij, dL, inv_inv]
      refine max_le ?_ (k1 _ (.inl hY) Y.2)
      simpa [mul_assoc] using k1 Y.1.1⁻¹ (.inr (by simpa using hY)) (inv_mem Y.2)
    · obtain ⟨η, h1, h1', Y, h2, w, h3, h4, h5, h6⟩ := hred _ ⟨u, hEK hu, rfl⟩
      refine ⟨⟨⟨η, adelicRadicalGL_le_normOne _ h1'⟩, h1'⟩, h1, ⟨⟨Y, adelicRadicalGL_le_normOne _ (hSN Y h2).1⟩, (hSN Y h2).1⟩, h2,
        ⟨⟨w, adelicRadicalGL_le_normOne _ h4⟩, h4⟩, fun Y' hY' => Subtype.ext (Subtype.ext (finite_comm_archimedeanSubgroupGL (hSN _ hY').2 h5)),
        fun z => ?_, Subtype.ext (Subtype.ext h6)⟩
      have h7 : pI (υ⁻¹ * w * υ).1 = 1 := by simp [h5]
      simp only [map_mul j, map_inv j, hij]
      show α ((g.1⁻¹ * w * g.1)⁻¹ * _) = _
      rw [show g.1⁻¹ * w * g.1 = k⁻¹ * (d⁻¹ * ((υ⁻¹ * w * υ) * d)) * k by rw [eg]; group,
        finite_comm_archimedeanSubgroupGL (mem_archimedeanSubgroupGL_of_isArchimedeanDiagonal hd) h7, inv_mul_cancel_left]
      exact h3 υ hυ k hk (by simp [h5]) _
  choose! B' hB' using key
  obtain ⟨B2, h2⟩ := (Set.finite_range B').bddAbove
  refine ⟨max B2 (B * 1 ^ 0 * |C| * (B1 * Real.exp D' ^ p) ^ (|r| + N) *
    (1 : ℝ) ^ (((0 : ℕ) : ℝ) * (|r| + N) - (0 : ℕ))), fun g => ?_⟩
  obtain ⟨γ, υ, hυ, τ, d, k, hk, hd, ht, e1⟩ := hS g.1
  have m : (rationalToAdelicGL₃ γ : AdelicGL F S0 ι) ∈ G1 F S0 _ := mem_normOneAdelicGL_iff.2 (adelicAbsDet_rationalGL γ)
  let g' : G1 F S0 ι := ⟨_, m⟩ * g
  have eφ : cv μ (fun x => α (j x)) φ (i g) = cv μ (fun x => α (j x)) φ (i g') := by
    simp only [cv, g', map_mul, mul_assoc, hΓ ⟨_, m⟩ (mem_ΓL.2 ⟨γ, rfl⟩)]
  refine ⟨γ, ?_⟩
  rw [eφ]
  rcases comb e (abs_nonneg c) D0 (fun a b h => (neg_le_neg (le_abs_self c)).trans (ht a b h))
    (hD υ (det_U fun a b h => (hU υ hυ a b h).1) (det_U fun a b h => (hU υ hυ a b h).2) τ d k hk hd
      (e1 ▸ mem_normOneAdelicGL_iff.1 g'.2)) with h | ⟨c0, hc0, s, s0, h3, h4⟩
  · exact le_max_of_le_right (arith (t := 1) (a := 1) (c3 := 1) (c := 0) (J := 0) (B1 := B1 * Real.exp D' ^ p)
      one_pos le_rfl (one_le_heightGL _ _) (by rw [e1, pow_zero, mul_one]; exact hB1 υ hυ k hk τ d _ hd h) B0 zero_le_one
      (abs_nonneg C) (abs_nonneg r) (by simp) (by simpa [g'] using (Hg g').1))
  · exact le_max_of_le_left ((hB' c0 hc0 g' υ hυ k hk τ d s hd e1 s0 h3 h4).trans (h2 ⟨c0, rfl⟩))
end LocalHarmonicAnalysis.CuspFormDecay
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals CellEstimates.MirabolicSeriesAndConstantTerms
open SymplecticTransfer.IteratedFiniteDifferences (AA)
variable {n : ℕ}
section alg
variable {A : Type} [CommRing A] {b c : Fin n}
def wV (n c : ℕ) : Fin n → ℤ := fun a => -((max ((a : ℕ) + 1) c : ℕ) : ℤ)
theorem rad_col {k : ℕ} {u : GL (Fin n) A} : Rad (wV n k) u.val ↔ Col k u :=
  forall₂_congr fun i j => imp_congr (by simp only [wV]; omega) (by simp [one_apply, eq_comm])
theorem sub_one_apply_eq_zero_of_columnUnipotent {k : ℕ} {u : GL (Fin n) A} (h : Col k u) {i j : Fin n} (hij : (j : ℕ) ≤ i ∨ (j : ℕ) < k) :
    (u.val - 1) i j = 0 := by
  rw [Matrix.sub_apply, h i j hij, Matrix.one_apply]; simp [eq_comm]
theorem conj_ent {k : ℕ} {a u : GL (Fin n) A} (ha : a ∈ rowGrp n k A) (h : Col k u) {p q : Fin n}
    (hpq : (q : ℕ) = p + 1) : (a * u * a⁻¹).val p q =
      if (q : ℕ) = k then ∑ i : {i : Fin n // (i : ℕ) < k}, a.val p i.1 * u.val i.1 q else u.val p q := by
  have e : (a * u * a⁻¹).val = 1 + a.val * (u.val - 1) * (a⁻¹).val := by
    rw [mul_sub, sub_mul, mul_one, a.mul_inv]; simp
  have ne : p ≠ q := fun e => by rw [e] at hpq; omega
  have e2 : (a.val * (u.val - 1) * (a⁻¹).val) p q = if k ≤ q then (a.val * (u.val - 1)) p q else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single q (fun j _ hj => ?_) (by simp)]
    · split_ifs with h1
      · rw [(inv_mem ha) q q h1 le_rfl, if_pos rfl, mul_one]
      · rw [Matrix.mul_apply, Finset.sum_eq_zero fun i _ => by rw [sub_one_apply_eq_zero_of_columnUnipotent h (.inr (by omega)), mul_zero], zero_mul]
    · have hj' : (j : ℕ) ≠ q := fun e => hj (Fin.ext e)
      by_cases h2 : (q : ℕ) < j ∧ k ≤ j
      · rw [Rows.zero (inv_mem ha) h2.2 h2.1, mul_zero]
      rw [Matrix.mul_apply, Finset.sum_eq_zero fun i _ => ?_, zero_mul]
      by_cases h1 : (j : ℕ) ≤ i ∨ (j : ℕ) < k
      · rw [sub_one_apply_eq_zero_of_columnUnipotent h h1, mul_zero]
      · rw [Rows.zero ha (i := p) (j := i) (by omega) (by omega), zero_mul]
  rw [e, Matrix.add_apply, one_apply_ne ne, zero_add, e2, Matrix.mul_apply]
  split_ifs with h1 h2 h2
  · rw [← Finset.sum_subtype (Finset.univ.filter fun i : Fin n => (i : ℕ) < k) (by simp)
      fun i => a.val p i * u.val i q, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h3
    · rw [Matrix.sub_apply, one_apply_ne (fun e => by rw [e] at h3; omega), sub_zero]
    · rw [sub_one_apply_eq_zero_of_columnUnipotent h (.inl (by omega)), mul_zero]
  · rw [Finset.sum_eq_single p (fun i _ hi => ?_) (by simp), ha p p (by omega) le_rfl, if_pos rfl, one_mul,
      Matrix.sub_apply, one_apply_ne ne, sub_zero]
    have hi' : (i : ℕ) ≠ p := fun e => hi (Fin.ext e)
    by_cases h3 : (i : ℕ) < p
    · rw [Rows.zero ha (by omega) h3, zero_mul]
    · rw [sub_one_apply_eq_zero_of_columnUnipotent h (.inl (by omega)), mul_zero]
  · omega
  · rw [h p q (.inr (by omega)), if_neg ne.symm]
abbrev IndexBelow (c : Fin n) := {i : Fin n // (i : ℕ) < c}
theorem superdiagonalSum_conj (hbc : (c : ℕ) = b + 1) {a u : GL (Fin n) A} (ha : a ∈ rowGrp n c A) (h : Col c u) :
    supA (a * u * a⁻¹).val = supA u.val - u.val b c + ∑ i : IndexBelow c, a.val b i.1 * u.val i.1 c := by
  have : supA (a * u * a⁻¹).val - supA u.val = ∑ i : IndexBelow c, a.val b i.1 * u.val i.1 c - u.val b c := by
    rw [superdiagonalSum_fin, superdiagonalSum_fin, ← Finset.sum_sub_distrib, Finset.sum_eq_single b (fun i _ hi => ?_) (by simp),
      ← Finset.sum_sub_distrib, Finset.sum_eq_single c (fun j _ hj => ?_) (by simp), if_pos hbc, if_pos hbc,
      conj_ent ha h hbc, if_pos rfl]
    · have : ¬ (j : ℕ) = b + 1 := fun e => hj (Fin.ext (by omega))
      simp [this]
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h1
      · rw [conj_ent ha h h1, if_neg fun e => hi (Fin.ext (by omega)), sub_self]
      · simp
  linear_combination this
theorem col_add {u v : GL (Fin n) A} (hu : Col c u) (hv : Col c v) (i : IndexBelow c) :
    (u * v).val i.1 c = u.val i.1 c + v.val i.1 c := by
  have e : (u * v).val = u.val + v.val - 1 + (u.val - 1) * (v.val - 1) := by simp [mul_sub, sub_mul]; abel
  have ne : i.1 ≠ c := fun e => by have := i.2; rw [e] at this; omega
  rw [e, Matrix.add_apply, Matrix.sub_apply, Matrix.add_apply, one_apply_ne ne, sub_zero, Matrix.mul_apply,
    Finset.sum_eq_zero fun j _ => ?_, add_zero]
  by_cases h : (j : ℕ) < c
  · rw [sub_one_apply_eq_zero_of_columnUnipotent hu (.inr h), zero_mul]
  · rw [sub_one_apply_eq_zero_of_columnUnipotent hv (.inl (by omega)), mul_zero]
theorem col_succ {u : GL (Fin n) A} (hu : Col c u) (h : ∀ i : IndexBelow c, u.val i.1 c = 0) : Col (c + 1) u := fun i j hij => by
  by_cases e : (j : ℕ) ≤ i ∨ (j : ℕ) < c
  · exact hu i j e
  · obtain rfl : j = c := Fin.ext (by omega)
    rw [if_neg fun e' => by rw [e'] at e; omega]; exact h ⟨i, by omega⟩
theorem Col.mono {k k' : ℕ} {u : GL (Fin n) A} (h : Col k' u) (hk : k ≤ k') : Col k u :=
  fun i j e => h i j (by omega)
theorem col_zero {u : GL (Fin n) A} (hu : Col (c + 1) u) (i : IndexBelow c) : u.val i.1 c = 0 := by
  have := i.2
  rw [hu i.1 c (.inr (by omega)), if_neg fun e => by rw [← e] at this; omega]
theorem row_le {k k' : ℕ} (h : k ≤ k') : rowGrp n k A ≤ rowGrp n k' A := fun _ ha i j hi => ha i j (h.trans hi)
def row (b c : Fin n) (γ : GL (Fin n) A) : IndexBelow c → A := fun i => γ.val b i.1
theorem row_mul {γ : GL (Fin n) A} (h : γ ∈ rowGrp n c A) (δ : GL (Fin n) A) (j : IndexBelow c) :
    row b c (δ * γ) j = ∑ i : IndexBelow c, row b c δ i * γ.val i.1 j.1 := by
  simp only [row]
  rw [Units.val_mul, Matrix.mul_apply, ← Finset.sum_subtype (Finset.univ.filter fun i : Fin n => (i : ℕ) < c)
    (by simp) fun i => δ.val b i * γ.val i j.1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h3
  · rfl
  · rw [Rows.zero h (not_lt.1 h3) (by have := j.2; omega), mul_zero]
theorem row_one (hbc : (c : ℕ) = b + 1) {γ : GL (Fin n) A} (h : γ ∈ rowGrp n c A) :
    row b c γ = row b c 1 ↔ γ ∈ rowGrp n b A := by
  refine ⟨fun e i j hi hj => ?_, fun e => funext fun i => ?_⟩
  · by_cases h1 : (c : ℕ) ≤ i
    · exact h i j h1 hj
    · obtain rfl : i = b := Fin.ext (by omega)
      have := congrFun e ⟨j, by have := Fin.le_def.1 hj; omega⟩
      simpa [row, one_apply, eq_comm] using this
  · have := e b i.1 le_rfl (Fin.le_def.2 (by have := i.2; omega))
    simpa [row, one_apply, eq_comm] using this
theorem row_eq (hbc : (c : ℕ) = b + 1) {γ γ' : GL (Fin n) A} (h : γ ∈ rowGrp n c A) (h' : γ' ∈ rowGrp n c A) :
    row b c γ = row b c γ' ↔ γ * γ'⁻¹ ∈ rowGrp n b A := by
  rw [← row_one hbc (mul_mem h (inv_mem h'))]
  refine ⟨fun e => funext fun j => ?_, fun e => funext fun j => ?_⟩
  · rw [row_mul (inv_mem h'), e, ← row_mul (inv_mem h'), mul_inv_cancel]
  · rw [← inv_mul_cancel_right γ γ', row_mul h', e, ← row_mul h', one_mul]
theorem row_ne [Nontrivial A] (hbc : (c : ℕ) = b + 1) {γ : GL (Fin n) A} (h : γ ∈ rowGrp n c A) :
    row b c γ ≠ 0 := fun e => by
  have := row_mul (b := b) (inv_mem h) γ ⟨b, by omega⟩
  rw [e] at this
  simp [row] at this
theorem row_surj {F : Type} [Field F] (hbc : (c : ℕ) = b + 1) {ξ : IndexBelow c → F} (h : ξ ≠ 0) :
    ∃ γ ∈ rowGrp n c F, row b c γ = ξ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  let x : Fin n → F := fun j => if h : (j : ℕ) < c then ξ ⟨j, h⟩ else 0
  let M : Matrix (Fin n) (Fin n) F := ((1 : Matrix _ _ F).updateRow i.1 x).submatrix (Equiv.swap i.1 b) id
  have d : M.det ≠ 0 := by
    have : ((1 : Matrix _ _ F).updateRow i.1 x).det = x i.1 := by
      rw [← cramer_transpose_apply]; simp
    rw [det_permute, this]
    exact mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap i.1 b)) with h | h <;> simp [h])
      (by simp only [x, dif_pos i.2]; exact hi)
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M d, fun p q hp hq => ?_, funext fun j => ?_⟩
  · have := i.2
    have h1 : p ≠ i.1 := fun e => by rw [e] at hp; omega
    have h2 : p ≠ b := fun e => by rw [e] at hp; omega
    show M p q = _
    simp [M, Equiv.swap_apply_of_ne_of_ne h1 h2, updateRow_ne h1, one_apply, eq_comm]
  · show M b j.1 = _
    simp only [M, submatrix_apply, Equiv.swap_apply_right, updateRow_self, id, x, dif_pos j.2]
end alg
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {b c : Fin n}
abbrev GG (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) := AdelicGL F S0 (Fin n)
variable (F S0 n) in
abbrev ColumnUnipotentRadical (k : ℕ) := adelicUnipotentRadicalGL F S0 (Fin n) (wV n k)
theorem mem_columnUnipotentRadical_iff {k : ℕ} {u : GG F S0 n} : u ∈ ColumnUnipotentRadical n F S0 k ↔ Col k u.1 ∧ Col k u.2 := by
  rw [mem_adelicRadicalGL_iff, rad_col, rad_col]
theorem columnUnipotentRadical_antitone {k k' : ℕ} (h : k ≤ k') : ColumnUnipotentRadical n F S0 k' ≤ ColumnUnipotentRadical n F S0 k := fun u hu =>
  mem_columnUnipotentRadical_iff.2 ⟨Col.mono (mem_columnUnipotentRadical_iff.1 hu).1 h, Col.mono (mem_columnUnipotentRadical_iff.1 hu).2 h⟩
def InR (k : ℕ) (g : GG F S0 n) : Prop := g.1 ∈ rowGrp n k _ ∧ g.2 ∈ rowGrp n k _
theorem InR.conj {k : ℕ} {g u : GG F S0 n} (h : InR k g) (hu : u ∈ ColumnUnipotentRadical n F S0 k) : g * u * g⁻¹ ∈ ColumnUnipotentRadical n F S0 k :=
  mem_columnUnipotentRadical_iff.2 ⟨(mem_columnUnipotentRadical_iff.1 hu).1.conj h.1, (mem_columnUnipotentRadical_iff.1 hu).2.conj h.2⟩
theorem InR.inv {k : ℕ} {g : GG F S0 n} (h : InR k g) : InR k g⁻¹ := ⟨inv_mem h.1, inv_mem h.2⟩
theorem inR_V {k k' : ℕ} {u : GG F S0 n} (h : u ∈ ColumnUnipotentRadical n F S0 k) : InR k' u :=
  ⟨unitriangular_le_rowGrp _ (mem_columnUnipotentRadical_iff.1 h).1.mem, unitriangular_le_rowGrp _ (mem_columnUnipotentRadical_iff.1 h).2.mem⟩
theorem inR_rat {k : ℕ} {γ : GL (Fin n) F} (h : γ ∈ rowGrp n k F) : InR (S0 := S0) k (rationalToAdelicGL₃ γ) :=
  ⟨map_rowGrp _ h, map_rowGrp _ h⟩
theorem rat_N {k k' : ℕ} {γ : GL (Fin n) F} (h : (rationalToAdelicGL₃ γ : GG F S0 n) ∈ ColumnUnipotentRadical n F S0 k) : γ ∈ rowGrp n k' F :=
  unitriangular_le_rowGrp _ (rad_col.1 (mem_unipotentRadicalGL.1 (rationalGL_mem_adelicRadicalGL_iff.1 h))).mem
def sA (u : GG F S0 n) : AA F S0 := (supA u.1.val, supA u.2.val)
def en (u : GG F S0 n) (i j : Fin n) : AA F S0 := (u.1.val i j, u.2.val i j)
def pc (c : Fin n) (u : GG F S0 n) : IndexBelow c → AA F S0 := fun i => en u i.1 c
theorem continuous_adelicEntry (i j) : Continuous fun u : GG F S0 n => en u i j :=
  ((gl_entry_cont _ _).comp continuous_fst).prodMk ((gl_entry_cont _ _).comp continuous_snd)
theorem sA_cont : Continuous (sA : GG F S0 n → _) :=
  (continuous_superdiagonalSum.comp (Units.continuous_val.comp continuous_fst)).prodMk
    (continuous_superdiagonalSum.comp (Units.continuous_val.comp continuous_snd))
theorem unitriangular_of_columnUnipotent {A : Type} [CommRing A] {k} {u : GL (Fin n) A} (h : Col k u) : UniT u := fun i j e => by
  rw [h i j (.inl e), one_apply]; simp [eq_comm]
theorem sA_mul {k k'} {u v : GG F S0 n} (hu : u ∈ ColumnUnipotentRadical n F S0 k) (hv : v ∈ ColumnUnipotentRadical n F S0 k') : sA (u * v) = sA u + sA v :=
  Prod.ext (superdiagonalSum_mul (unitriangular_of_columnUnipotent (mem_columnUnipotentRadical_iff.1 hu).1) (unitriangular_of_columnUnipotent (mem_columnUnipotentRadical_iff.1 hv).1))
    (superdiagonalSum_mul (unitriangular_of_columnUnipotent (mem_columnUnipotentRadical_iff.1 hu).2) (unitriangular_of_columnUnipotent (mem_columnUnipotentRadical_iff.1 hv).2))
theorem sA_rat (γ : GL (Fin n) F) : sA (rationalToAdelicGL₃ γ : GG F S0 n) = toA F S0 (supA γ.val) :=
  Prod.ext (superdiagonalSum_map₂ (toSemilocalRing F S0) γ.val) (superdiagonalSum_map₂ (toFiniteAdelesAway F S0) γ.val)
theorem sA_conj (hbc : (c : ℕ) = b + 1) {γ : GL (Fin n) F} (h : γ ∈ rowGrp n c F) {u : GG F S0 n}
    (hu : u ∈ ColumnUnipotentRadical n F S0 c) : sA (rationalToAdelicGL₃ γ * u * (rationalToAdelicGL₃ γ)⁻¹) =
      sA u - en u b c + ∑ i : IndexBelow c, toA F S0 (row b c γ i) * pc c u i :=
  Prod.ext ((superdiagonalSum_conj hbc (inR_rat h).1 (mem_columnUnipotentRadical_iff.1 hu).1).trans (by simp [Prod.fst_sum, sA, en, pc]; rfl))
    ((superdiagonalSum_conj hbc (inR_rat h).2 (mem_columnUnipotentRadical_iff.1 hu).2).trans (by simp [Prod.snd_sum, sA, en, pc]; rfl))
theorem columnProjection_mul {u v : GG F S0 n} (hu : u ∈ ColumnUnipotentRadical n F S0 c) (hv : v ∈ ColumnUnipotentRadical n F S0 c) : pc c (u * v) = pc c u + pc c v :=
  funext fun i => Prod.ext (col_add (mem_columnUnipotentRadical_iff.1 hu).1 (mem_columnUnipotentRadical_iff.1 hv).1 i) (col_add (mem_columnUnipotentRadical_iff.1 hu).2 (mem_columnUnipotentRadical_iff.1 hv).2 i)
theorem columnProjection_eq_zero {u : GG F S0 n} (hu : u ∈ ColumnUnipotentRadical n F S0 (c + 1)) : pc c u = 0 :=
  funext fun i => Prod.ext (col_zero (mem_columnUnipotentRadical_iff.1 hu).1 i) (col_zero (mem_columnUnipotentRadical_iff.1 hu).2 i)
theorem mem_succ {u : GG F S0 n} (hu : u ∈ ColumnUnipotentRadical n F S0 c) (h : pc c u = 0) : u ∈ ColumnUnipotentRadical n F S0 (c + 1) :=
  mem_columnUnipotentRadical_iff.2 ⟨col_succ (mem_columnUnipotentRadical_iff.1 hu).1 fun i => congrArg Prod.fst (congrFun h i),
    col_succ (mem_columnUnipotentRadical_iff.1 hu).2 fun i => congrArg Prod.snd (congrFun h i)⟩
theorem radical_le_columnUnipotentRadical (hbc : (c : ℕ) = b + 1) : adelicUnipotentRadicalGL F S0 (Fin n) (CuspFormDecay.wc b) ≤ ColumnUnipotentRadical n F S0 c := fun u hu => by
  have k : ∀ x y, wV n c x ≤ wV n c y → CuspFormDecay.wc b x ≤ CuspFormDecay.wc b y := fun x y h => not_lt.1 fun e => by
    have := CuspFormDecay.wc_lt_wc_iff.1 e
    simp only [wV, Fin.le_def, Fin.lt_def] at h this; omega
  exact mem_adelicRadicalGL_iff.2 ⟨fun x y h => (mem_adelicRadicalGL_iff.1 hu).1 x y (k x y h), fun x y h => (mem_adelicRadicalGL_iff.1 hu).2 x y (k x y h)⟩
def sc (b c : Fin n) (x : IndexBelow c → AA F S0) : GG F S0 n :=
  CuspFormDecay.uA b fun p => if h : (p.1 : ℕ) < c then x ⟨p.1, h⟩ else 0
theorem sc_cont : Continuous (sc b c : (IndexBelow c → AA F S0) → _) :=
  CuspFormDecay.continuous_adelicUnipotent₂.comp (continuous_pi fun p => by split_ifs <;> fun_prop)
theorem sc_mem (hbc : (c : ℕ) = b + 1) (x) : (sc b c x : GG F S0 n) ∈ ColumnUnipotentRadical n F S0 c := radical_le_columnUnipotentRadical hbc (CuspFormDecay.adelicUnipotent_mem_radical₂ _)
theorem columnProjection_columnSection (hbc : (c : ℕ) = b + 1) (x : IndexBelow c → AA F S0) : pc c (sc b c x) = x := funext fun i => by
  have h := i.2
  have ne : i.1 ≠ c := fun e => by rw [e] at h; omega
  have l : CuspFormDecay.wc b c < CuspFormDecay.wc b i.1 := CuspFormDecay.wc_lt_wc_iff.2 ⟨Fin.le_def.2 (by omega), Fin.lt_def.2 (by omega)⟩
  refine Prod.ext ?_ ?_ <;> simp [pc, en, sc, CuspFormDecay.uA, CuspFormDecay.unipotentOfMatrix_val, CuspFormDecay.mk_apply, l, Fin.lt_def.2 h, one_apply_ne ne]
theorem isRationalAdditiveSurjection_columnProjection (hbc : (c : ℕ) = b + 1) : IsRationalAdditiveSurjection₂ (ΓL F S0 (Fin n)) (ColumnUnipotentRadical n F S0 c) fun u => pc c u.1 :=
  ⟨continuous_pi fun i => (continuous_adelicEntry _ _).comp continuous_subtype_val, fun u v => columnProjection_mul u.2 v.2, fun γ h => by
    obtain ⟨δ, e⟩ := mem_ΓL.1 h
    exact ⟨fun i => δ.val i.1 c, e ▸ rfl⟩, fun x => ⟨⟨_, sc_mem hbc x⟩, columnProjection_columnSection hbc x⟩⟩
theorem superdiagonalSum_eq_entry_of_mem_radical (hbc : (c : ℕ) = b + 1) {u : GG F S0 n} (hu : u ∈ adelicUnipotentRadicalGL F S0 (Fin n) (CuspFormDecay.wc b)) : sA u = en u b c := by
  have k : ∀ {A : Type} [CommRing A] {x : Matrix (Fin n) (Fin n) A}, Rad (CuspFormDecay.wc b) x → supA x = x b c :=
    fun {A} _ x hx => by
    rw [superdiagonalSum_fin, Finset.sum_eq_single b (fun i _ hi => Finset.sum_eq_zero fun j _ => ?_) (by simp),
      Finset.sum_eq_single c (fun j _ hj => if_neg fun e => hj (Fin.ext (by omega))) (by simp), if_pos hbc]
    split_ifs with e
    · rw [hx i j (not_lt.1 fun l => hi (Fin.ext (by
        have := CuspFormDecay.wc_lt_wc_iff.1 l; simp only [Fin.le_def, Fin.lt_def] at this; omega))),
        one_apply_ne fun e' => by rw [e'] at e; omega]
    · rfl
  exact Prod.ext (k (mem_adelicRadicalGL_iff.1 hu).1) (k (mem_adelicRadicalGL_iff.1 hu).2)
end LocalHarmonicAnalysis.Four
end
end
