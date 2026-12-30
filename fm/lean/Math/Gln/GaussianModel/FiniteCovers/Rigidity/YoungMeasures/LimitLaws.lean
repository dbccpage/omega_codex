import Gln.GaussianModel.FiniteCovers.Rigidity.Superrigidity.PossibleValues
import Gln.GaussianModel.FiniteCovers.Rigidity.YoungMeasures.YoungVagueLimits
import Gln.GaussianModel.Foundations.SlidingFunctions.ConditionalMeans.TestFunctions
import Mathlib.Probability.Kernel.Representation

namespace FiniteCoverTheory.Rigid.Measures
open GaussianFoundations Filter Topology MeasureTheory ProbabilityTheory Set Metric
open SlidingFunctions (weights)

variable {Z : Flow} {𝕜 : Type} [NormedField 𝕜] [ProperSpace 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Kernel Z 𝕜} {φ : Z → 𝕜}

structure Selects (ν : Kernel Z 𝕜) (φ : Z → 𝕜) : Prop where
  measurable : Measurable φ
  mem : ∀ᵐ ζ, φ ζ ∈ (ν ζ).support

theorem measurable_ball [IsMarkovKernel ν] {α : Type} [MeasurableSpace α] {f : α → Z} {g : α → 𝕜} (h : Measurable f) (k : Measurable g) (r) :
    Measurable fun a => ν (f a) (ball (g a) r) :=
  (ν.comap f h).measurable_kernel_prodMk_left (t := {p | dist p.2 (g p.1) < r}) (measurableSet_lt (by fun_prop) measurable_const)

theorem exists_point [IsMarkovKernel ν] (h : ∀ φ φ', Selects ν φ → Selects ν φ' → φ =ᵐ[volume] φ') :
    ∃ φ, Selects ν φ ∧ ∀ᵐ ζ, ∀ᵐ x ∂ν ζ, x = φ ζ := by
  obtain ⟨F, m, e⟩ := ν.exists_measurable_map_eq_unitInterval
  have s : ∀ᵐ t, Selects ν (F · t) := by
    refine ((Measure.ae_ae_comm ?_).1 (.of_forall fun ζ => ae_of_ae_map (f := F ζ) m.of_uncurry_left.aemeasurable
      (p := (· ∈ (ν ζ).support)) (e ζ ▸ Measure.support_mem_ae))).mono fun t h => ⟨m.of_uncurry_right, h⟩
    simp only [nhds_basis_ball_inv_nat_succ.mem_measureSupport, forall_const, ofPred_forall]
    exact .iInter fun n => measurableSet_lt measurable_const (measurable_ball measurable_fst m _)
  obtain ⟨u, k⟩ := s.exists
  refine ⟨_, k, ((Measure.ae_ae_comm (p := fun ζ t => F ζ t = F ζ u) (measurableSet_eq_fun m (k.1.comp measurable_fst))).2
    (s.mono fun t s => h _ _ s k)).mono fun ζ h => ?_⟩
  rwa [← e, ae_map_iff m.of_uncurry_left.aemeasurable measurableSet_eq]

theorem Selects.le [IsMarkovKernel ν] (h : Selects ν φ) {κ} (r : IsRegion κ) {ε} (e : 0 < ε) : ∃ n : ℕ, ∀ H : Z → 𝕜 → ℝ, Continuous H.uncurry →
    (∀ ζ, LipschitzWith 1 (H ζ)) → (∀ ζ x, H ζ x ∈ Icc 0 1) → ∫ ζ, κ ζ * H ζ (φ ζ) ≤ 2 * ε + n * ∫ ζ, κ ζ * ∫ x, H ζ x ∂ν ζ := by
  have i : Integrable κ := r.smooth.continuous.integrable_of_hasCompactSupport r.compact
  let w (n : ℕ) (ζ) := if 1 ≤ n * (ν ζ).real (ball (φ ζ) ε) then ε else 1
  have m (n) : Measurable (w n) :=
    .ite (measurableSet_le measurable_const ((measurable_ball measurable_id h.1 ε).ennreal_toReal.const_mul _)) measurable_const measurable_const
  have b (n ζ) : ‖w n ζ‖ ≤ max ε 1 := by simp only [w]; split_ifs <;> simp [abs_of_pos e]
  have j (n) := i.mul_bdd (m n).aestronglyMeasurable (.of_forall (b n))
  have t : Tendsto (fun n => ∫ ζ, κ ζ * w n ζ) atTop (𝓝 (∫ ζ, κ ζ * ε)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (j n).1) (i.norm.mul_const (max ε 1))
      (fun n => .of_forall fun ζ => norm_mul_le_of_le le_rfl (b n ζ)) (h.2.mono fun ζ s => tendsto_nhds_of_eventually_eq ?_)
    have : 0 < (ν ζ).real (ball (φ ζ) ε) := ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).1 s _ (ball_mem_nhds _ e)).ne' (by simp)
    exact ((tendsto_natCast_atTop_atTop.atTop_mul_const this).eventually_ge_atTop 1).mono fun n l => by simp [w, l]
  rw [integral_mul_const, r.integral] at t
  obtain ⟨n, small⟩ := (t.eventually_le_const (u := 2 * ε) (by linarith)).exists
  refine ⟨n, fun H c l u => ?_⟩
  have one (ζ x) : ‖H ζ x‖ ≤ 1 := (abs_of_nonneg (u ζ x).1).trans_le (u ζ x).2
  have k : Integrable fun ζ => κ ζ * ∫ x, H ζ x ∂ν ζ := i.mul_bdd (c := 1) c.stronglyMeasurable.integral_kernel_prod_right.aestronglyMeasurable
    (.of_forall fun ζ => by simpa using norm_integral_le_of_norm_le_const (μ := ν ζ) (.of_forall (one ζ)))
  grw [← small, ← integral_const_mul, ← integral_add (j n) (k.const_mul _)]
  refine integral_mono_of_nonneg (.of_forall fun ζ => mul_nonneg (r.nonneg ζ) (u ..).1) ((j n).add (k.const_mul _)) (.of_forall fun ζ => ?_)
  dsimp only
  rw [mul_left_comm, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (r.nonneg ζ)
  have pos : 0 ≤ n * ∫ x, H ζ x ∂ν ζ := mul_nonneg n.cast_nonneg (integral_nonneg fun x => (u ζ x).1)
  simp only [w]
  split_ifs with big
  swap; linarith [(u ζ (φ ζ)).2]
  obtain le | le := le_total (H ζ (φ ζ) - ε) 0
  · linarith
  have : ball (φ ζ) ε ⊆ {x | H ζ (φ ζ) - ε ≤ H ζ x} := fun x s => by
    have := (l ζ).le_add_mul (φ ζ) x
    simp only [NNReal.coe_one, mem_ofPred_eq] at this ⊢
    linarith [mem_ball'.1 s]
  grw [← mul_meas_ge_le_integral_of_nonneg (μ := ν ζ) (.of_forall fun x => (u ζ x).1)
    (.of_bound (l ζ).continuous.aestronglyMeasurable 1 (.of_forall (one ζ))) (H ζ (φ ζ) - ε), ← measureReal_mono this]
  nlinarith

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {T : SlidingFunctions.Tower D Z} {z : ℕ → Z} {ξ : ℕ → ℝ} {ψ : ℕ → Z → 𝕜}

variable (T z ψ ν) in
structure HasLaw : Prop where
  markov : IsMarkovKernel ν
  bounded (B) : ∃ C, ∀ᵐ ζ, |Z.pos ζ| ≤ B → ∀ x ∈ (ν ζ).support, ‖x‖ ≤ C
  tendsto (κ : Z → ℝ) (H : Z → 𝕜 → ℝ) : Continuous κ → HasCompactSupport κ → Continuous H.uncurry → (∀ ζ x, H ζ x ∈ Icc 0 1) →
    Tendsto (fun j => ∫ ω, κ (T.θ ω * (z j)⁻¹) * H (T.θ ω * (z j)⁻¹) (ψ j (T.θ ω)) ∂weights D) atTop (𝓝 (∫ ζ, κ ζ * ∫ x, H ζ x ∂ν ζ))

theorem exists_law (h : StaysBounded T ξ ψ) : ∃ (e : ℕ → ℕ) (ν : _), StrictMono e ∧ HasLaw ν T (fun j => Z.real (ξ (e j))) (ψ ∘ e) := by
  let F (j ω) := (T.θ ω * (Z.real (ξ j))⁻¹, ψ j (T.θ ω))
  have m (j) : Measurable (F j) := have := h.measurable j; by fun_prop
  have int (j) {G : Z × 𝕜 → ℝ} (c : Continuous G) := integral_map (μ := weights D) (m j).aemeasurable c.aestronglyMeasurable
  have slab {K} (k : IsCompact K) : ∃ B, ∀ j ω, (F j ω).1 ∈ K → |Real.log ω.1 - ξ j| ≤ B :=
    (k.exists_bound_of_continuousOn Z.continuous_pos.continuousOn).imp fun B b j ω s => by
      simpa only [F, T.pos_θ_mul_inv, Z.pos_real, Real.norm_eq_abs] using b _ s
  obtain ⟨e, ν, s, n, b, t⟩ := exists_young (μ := fun j => (weights D).map (F j)) (m := volume)
    (fun K k => let ⟨B, b⟩ := slab k; ⟨(8 * B + 4).toNNReal, fun j => by
      rw [Measure.map_apply (m j) (measurable_fst k.measurableSet)]
      exact (measure_mono fun ω s => by have := b j ω s; grind).trans
        ((SlidingFunctions.weights_Icc_le (ξ j - B) (ξ j + B)).trans (ENNReal.ofReal_le_ofReal (by linarith)))⟩)
    (fun κ => let ⟨_, w⟩ := SlidingFunctions.Means.exists_within (g := κ) κ.continuous κ.hasCompactSupport
      ((w.tendsto_of_continuous T κ.continuous).comp h.recedes).congr fun j => (int j (G := fun p => κ p.1) (by fun_prop)).symm)
    fun K k => let ⟨B, b⟩ := slab k; let ⟨C, c⟩ := h.bounded B; ⟨_, isCompact_closedBall 0 C, tendsto_nhds_bot_mono' c fun j => by
      rw [Measure.map_apply (m j) (k.measurableSet.prod measurableSet_closedBall.compl)]
      exact measure_mono fun ω s => ⟨b j ω s.1, by simpa using s.2⟩⟩
  refine ⟨e, ν, s, n, fun B => ?_, fun κ H c k l u =>
    (t ⟨⟨κ, c⟩, k⟩ H.uncurry l fun _ => u ..).congr fun j => int _ (c.fst'.mul l)⟩
  obtain ⟨A, a, b⟩ := b _ (SlidingFunctions.Means.isCompact_within Z B)
  exact a.isBounded.exists_norm_le.imp fun C c => b.mono fun ζ b l x s => c x (b l s)

namespace HasLaw

omit [ProperSpace 𝕜] [BorelSpace 𝕜] in
theorem translate (h : HasLaw ν T (fun j => Z.real (ξ j)) ψ) (g) : HasLaw (ν.comap _ (measurable_mul_const g)) T (fun j => Z.real (ξ j) * g) ψ where
  markov := have := h.markov; inferInstance
  bounded B := (h.bounded (B + |Z.pos g|)).imp fun C c =>
    ((measurePreserving_mul_right volume g).quasiMeasurePreserving.ae c).mono fun ζ c l => c (by grw [Z.pos_mul, abs_add_le, l])
  tendsto κ H c k l u := by
    have := h.tendsto (fun ζ => κ (ζ * g⁻¹)) (fun ζ => H (ζ * g⁻¹)) (by fun_prop) (k.comp_homeomorph (.mulRight g⁻¹))
      (l.comp ((continuous_mul_const g⁻¹).prodMap continuous_id)) fun _ => u _
    rw [← integral_mul_right_eq_self _ g] at this
    simp only [Z.real_comm _ g, mul_inv_rev, ← mul_assoc]
    simpa using this

theorem possible (h : HasLaw ν T z ψ) (s : Selects ν φ) : ∃ φ', Possible T z ψ φ' ∧ φ' =ᵐ[volume] φ := by
  have := h.markov
  have := s.1
  choose C c using fun n : ℕ => h.bounded n
  let U := {ζ | ∀ n : ℕ, |Z.pos ζ| ≤ n → ‖φ ζ‖ ≤ C n}
  have e : U.indicator φ =ᵐ[volume] φ := by
    filter_upwards [s.2, ae_all_iff.2 c] with ζ m c using indicator_of_mem (s := U) (fun n l => c n l _ m) _
  have k : Selects ν (U.indicator φ) := ⟨s.1.indicator (measurableSet_setOfPred.2 (by fun_prop)), (e.and s.2).mono fun ζ m => m.1 ▸ m.2⟩
  refine ⟨_, ⟨k.1, fun B => ⟨max (C ⌈B⌉₊) 0, fun ζ l => ?_⟩, fun {κ} r ε p => ?_⟩, e⟩
  · by_cases m : ζ ∈ U
    · simp [m, m _ (l.trans (Nat.le_ceil B))]
    · simp [m]
  obtain ⟨n, le⟩ := k.le r (ε := ε / 3) (by positivity)
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt (a := ε / 3) (by positivity) n
  refine ⟨η, q, fun H c l u f => ?_⟩
  replace c := continuous_prod_of_continuous_lipschitzWith' H.uncurry 1 l c
  grw [le H c l u, le_of_tendsto_of_frequently (h.tendsto κ H r.smooth.continuous r.compact c u) (b := η) (by simpa [SlidingFunctions.Frobenius.total] using f)]
  linarith

omit [ProperSpace 𝕜] [BorelSpace 𝕜] in
theorem convergesTo (h : HasLaw ν T (fun j => Z.real (ξ j)) ψ) {Φ : C(Z, 𝕜)} (e : ∀ᵐ ζ, ∀ᵐ x ∂ν ζ, x = Φ ζ)
    (m : ∀ j, Measurable fun θ => dist (ψ j θ) (Φ (θ * (Z.real (ξ j))⁻¹))) : ConvergesTo T ξ ψ Φ := fun B ε p => by
  obtain ⟨κ, one, k, -, u⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen (SlidingFunctions.Means.isCompact_within Z B) isOpen_univ (subset_univ _)
  let H (ζ x) := min (dist x (Φ ζ) / ε) 1
  have b (ζ x) : H ζ x ∈ Icc 0 1 := ⟨by positivity, min_le_right ..⟩
  have t := ENNReal.tendsto_ofReal (h.tendsto κ H κ.continuous k (by fun_prop) b)
  rw [integral_eq_zero_of_ae (e.mono fun ζ e => mul_eq_zero_of_right _ (integral_eq_zero_of_ae (e.mono fun x e => by simp [H, e]))),
    ENNReal.ofReal_zero] at t
  refine tendsto_nhds_bot_mono' t fun j => Integrable.measure_le_integral ((T.integrable_total (.of_continuous κ.continuous k) _).mul_bdd
    ((((m j).comp (by fun_prop)).div_const ε).min measurable_const).aestronglyMeasurable (.of_forall fun _ => (abs_of_nonneg (b ..).1).trans_le (b ..).2))
    (.of_forall fun _ => mul_nonneg (u _).1 (b ..).1) fun ω s => one_le_mul_of_one_le_of_one_le (one ?_).ge (le_min ((one_le_div p).2 s.2.le) le_rfl)
  simpa only [mem_ofPred_eq, T.pos_θ_mul_inv, Z.pos_real] using s.1

end FiniteCoverTheory.Rigid.Measures.HasLaw
