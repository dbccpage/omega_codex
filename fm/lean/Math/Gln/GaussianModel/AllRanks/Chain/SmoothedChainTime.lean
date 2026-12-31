import Gln.GaussianModel.AllRanks.Chain.SmoothedBallMeasure

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Set
open Matrix hiding vec

variable {n j j' : ℕ} (c : Chain n) {b : BlurredBall n j} {b' : BlurredBall n j'} {z s t t' : ℝ} {ρ : ℝ → ℝ} {φ : Test (Fin n) ℝ}

theorem tendsto_upto_G_sub_tailPart {α : Type} {l : Filter α} {f : α → ℝ} (a : ∀ i, c.Atomic (f i)) (g : ∀ s, c.Atomic s → ∀ᶠ i in l, s ≤ f i) (h : ∫ x, φ x = 0) :
    Tendsto (fun i => c.upto (f i) φ) l (𝓝 (c.G φ - c.late φ)) := by
  obtain ⟨all, -, z⟩ | ⟨e, k, -, z⟩ := c.atomic_cases
  · rw [z, LinearMap.zero_apply, sub_zero]; exact (c.tendsto_upto_atTop h).comp (tendsto_atTop.2 fun s => g s (all s))
  rw [z φ h, sub_sub_cancel]
  exact ((c.continuous_upto φ).tendsto e).comp <| tendsto_order.2
    ⟨fun s l => have ⟨r, l, R⟩ := ((k s).2 l).exists_gt; (g r R).mono fun _ => l.trans_le, fun s l => .of_forall fun i => ((k _).1 (a i)).trans l⟩

theorem SmoothedBallAction.continuous_div (b : BlurredBall n j) (φ : Test (Fin n) ℝ) (z : ℝ) : Continuous fun r => ∫ x, φ x ∂(b.flow (r / z)).measure :=
  (SmoothedBallAction.continuous_flow b φ).comp (continuous_id.div_const z)

structure Blurs (b : BlurredBall n j) (z : ℝ) (ρ : ℝ → ℝ) : Prop where
  pos : 0 < z
  ne_zero : b.q' ≠ 0
  mono : StrictMono ρ
  lower : IsLowerSet (range ρ)
  upto_sub : ∀ t t' φ, c.upto (ρ t') φ - c.upto (ρ t) φ = ∫ r in t..t', ∫ x, φ x ∂(b.flow (r / z)).measure
  carried : ∀ s ∉ range ρ, ∀ t t', ∀ᵐ x ∂c.fwd.green (ρ t) (ρ t'), x ∈ c.fwd.stab s

structure Centred (b : BlurredBall n j) (z : ℝ) (ρ : ℝ → ℝ) : Prop extends c.Blurs b z ρ where
  tendsto : ∀ φ, Tendsto (fun t => c.upto (ρ t) φ - φ 0 * t) atBot (𝓝 0)

structure IsSmoothedChain (b : BlurredBall n j) : Prop where
  z_pos : 0 < c.z
  hidden : ∃ ρ, c.Centred b c.z ρ

variable {c}

namespace Blurs

variable (h : c.Blurs b z ρ)
include h

theorem green_apply (l : t ≤ t') {A} (m : MeasurableSet A) : c.fwd.green (ρ t) (ρ t') A = ∫⁻ r in Ioc t t', (b.flow (r / z)).measure A := by
  have k : Measurable fun r => (b.flow (r / z)).measure := (SmoothedBallAction.measurable_flow b).comp (by fun_prop)
  rw [← Measure.bind_apply m k.aemeasurable]; congr 1
  refine (c.fwd.integrates _ _).ext_lintegral fun φ p => ?_
  rw [Measure.lintegral_bind k.aemeasurable φ.continuous.measurable.ennreal_ofReal.aemeasurable, ← c.upto_sub (h.mono.monotone l), h.upto_sub,
    intervalIntegral.integral_of_le l, ofReal_integral_eq_lintegral_ofReal (SmoothedBallAction.continuous_div b φ z).integrableOn_Ioc (.of_forall fun _ => integral_nonneg p)]
  exact lintegral_congr fun r => (ofReal_integral_eq_lintegral_ofReal (BlurredBall.integrable _ φ) (.of_forall p)).symm

theorem mem_of_ae {C} (k : IsClosed C) (l : t < t') (a : ∀ᵐ x ∂c.fwd.green (ρ t) (ρ t'), x ∈ C) (w : Fin j → ℚ) (v) :
    vec (b.pos (fun i => w i) + WithLp.toLp 2 (b.q' *ᵥ v)) (b.fin w) ∈ C := by
  have m := k.measurableSet.compl
  have : NeZero (volume.restrict (Ioc t t')) := ⟨by simpa⟩
  obtain ⟨r, e⟩ := ((lintegral_eq_zero_iff ((Measure.measurable_coe m).comp ((SmoothedBallAction.measurable_flow b).comp (measurable_id.div_const z)))).1
    ((h.green_apply l.le m).symm.trans a)).exists
  have := Measure.support_subset_of_isClosed k e (SmoothedBallAction.mem_support (b.flow (r / z)) w ((Real.exp (2 * (r / z)))⁻¹ • v))
  rwa [show (b.flow (r / z)).q' = Real.exp (2 * (r / z)) • b.q' from rfl, smul_mulVec, mulVec_smul, smul_inv_smul₀ (Real.exp_ne_zero _)] at this

theorem mem_stab (o : s ∉ range ρ) (t : Fin j → ℚ) (v) : vec (b.pos (fun i => t i) + WithLp.toLp 2 (b.q' *ᵥ v)) (b.fin t) ∈ c.fwd.stab s :=
  h.mem_of_ae (c.isClosed_stab s) one_pos (h.carried s o 0 1) t v

theorem atomic_iff : c.Atomic s ↔ s ∈ range ρ := by
  refine ⟨not_imp_comm.1 fun o => .inl ?_, ?_⟩
  · obtain ⟨i, e⟩ := not_forall.1 (mt ext_of_mulVec_single h.ne_zero)
    exact ⟨WithLp.toLp 2 (b.q' *ᵥ Pi.single i 1), by simpa using! e, fun a => by
      have := h.mem_stab o 0 (a • (Pi.single i 1 : Fin n → ℝ))
      rwa [SmoothedBallAction.pos_cast_zero, zero_add, map_zero, mulVec_smul] at this⟩
  rintro ⟨t, rfl⟩ line
  have ap {A} (m : MeasurableSet A) (y) := h.green_apply (lt_add_one t).le (SmoothedBallAction.measurableSet_slice m y)
  set ν := c.fwd.green (ρ t) (ρ (t + 1))
  have one : ν {x | real x ∈ univ ∧ finite x = 0} = 1 := by
    have e (b : BlurredBall n j) := SmoothedBallAction.measure_slice b .univ 0
    simp only [map_zero, SmoothedBallAction.quad_cast_zero, SmoothedBallAction.pos_cast_zero] at e
    rw [ap .univ]; simp only [e]; simp
  have move {w y A} (m : MeasurableSet A) (i : vec w y ∈ c.fwd.stab (ρ t)) : ν {x | real x ∈ A ∧ finite x = y} = ν {x | w + real x ∈ A ∧ finite x = 0} := by
    conv_lhs => rw [← show ν.map _ = ν from i _ _ le_rfl, Measure.map_apply (by fun_prop) (SmoothedBallAction.measurableSet_slice m y)]
    simp
  obtain ⟨w, o, i⟩ | line := line
  · obtain ⟨k, o⟩ : ∃ k, w k ≠ 0 := not_forall.1 fun e => o (PiLp.ext e)
    have m (a : ℤ) : MeasurableSet {u : Euc (Fin n) | ⌊u k⌋ = a} := (Measurable.floor (by fun_prop)) (measurableSet_singleton a)
    have := measure_iUnion (μ := ν) (fun a a' e => disjoint_left.2 fun x p q => e (p.1.symm.trans q.1)) fun a => SmoothedBallAction.measurableSet_slice (m a) 0
    simp only [fun a : ℤ => move (m a) (i (a / w k))] at this
    rw [show (⋃ a : ℤ, _) = {x : Fin n → 𝔸 | real x ∈ univ ∧ finite x = 0} by ext; simp, one] at this
    simp [o, ENNReal.top_mul'] at this
    split_ifs at this <;> simp at this
  obtain ⟨y, odd, o, i⟩ := (hasLineAt_iff Nat.prime_two).1 (line 2 Nat.prime_two)
  obtain ⟨v, rfl⟩ : ∃ v, b.fin v = y := by_contra fun no => by
    have := (move .univ (one_smul 𝔸f y ▸ i 1)).trans one
    rw [ap .univ] at this
    simp only [fun a => not_not.1 (mt (SmoothedBallAction.exists_fin_eq (b.flow a)).2 no), lintegral_zero, zero_ne_one] at this
  refine o (b.fin_mem_lattice.2 ⟨0, funext fun k => ?_⟩)
  obtain ⟨d, l⟩ := exists_nat_gt |v k|
  obtain ⟨m, rfl⟩ := b.fin_mem_lattice.1 (odd (2 * d + 1) (by omega))
  have : |(m k : ℚ)| < 1 := by rw [abs_mul, Nat.abs_cast] at l; push_cast at l; nlinarith [d.cast_nonneg (α := ℚ)]
  simp [Int.abs_lt_one_iff.1 (mod_cast this : |m k| < 1)]

theorem map_atBot : map ρ atBot = atBot := by
  refine le_antisymm (h.mono.monotone.tendsto_atBot_atBot fun s => (h.lower (min_le_right s (ρ 0)) ⟨0, rfl⟩).imp fun _ e => e.trans_le inf_le_left) fun U m => ?_
  obtain ⟨t, k⟩ := eventually_atBot.1 m
  filter_upwards [eventually_le_atBot (ρ t)] with s l
  obtain ⟨r, rfl⟩ := h.lower l ⟨t, rfl⟩
  exact k r (h.mono.le_iff_le.1 l)

theorem exists_integrableOn : ∃ β : Test (Fin n) ℝ, β 0 = 1 ∧ IntegrableOn (fun r => (∫ x, β x ∂(b.flow (r / z)).measure) - 1) (Iic 0) := by
  obtain ⟨β, o, C, k⟩ := SmoothedBallAction.exists_early b
  refine ⟨β, o, ((integrableOn_exp_mul_Iic (div_pos two_pos h.pos) 0).mul_const C).mono' ((SmoothedBallAction.continuous_div b β z).sub continuous_const).aestronglyMeasurable ?_⟩
  exact ae_restrict_of_forall_mem measurableSet_Iic fun r l => (k _ (div_nonpos_of_nonpos_of_nonneg l h.pos.le)).trans_eq (by ring_nf)

theorem exists_centred : ∃ a, c.Centred (b.flow (a / z)) z fun t => ρ (t + a) := by
  obtain ⟨β, o, i⟩ := h.exists_integrableOn
  obtain ⟨a, k⟩ : ∃ a, Tendsto (fun t => t - c.upto (ρ t) β) atBot (𝓝 a) :=
    ⟨_, ((intervalIntegral_tendsto_integral_Iic 0 i tendsto_id).sub_const (c.upto (ρ 0) β)).congr fun t => by
      rw [intervalIntegral.integral_sub ((SmoothedBallAction.continuous_div b β z).intervalIntegrable _ _) intervalIntegrable_const, ← h.upto_sub]; simp; ring⟩
  have e : (range fun t => ρ (t + a)) = range ρ := (add_right_surjective a).range_comp ρ
  refine ⟨a, ⟨h.pos, smul_ne_zero (Real.exp_ne_zero _) h.ne_zero, h.mono.comp (strictMono_id.add_const a), e ▸ h.lower, fun t t' φ => ?_,
    fun s m _ _ => h.carried s (e ▸ m) _ _⟩, fun φ => ?_⟩
  · rw [h.upto_sub, ← intervalIntegral.integral_comp_add_right]; simp only [SmoothedBallAction.flow_flow, add_div]
  have := (((c.tendsto_upto_atBot (φ := φ - φ 0 • β) (by simp [o])).comp h.map_atBot.le).sub ((k.sub_const a).const_mul (φ 0))).comp
    (tendsto_atBot_add_const_right _ a tendsto_id)
  convert this using 2
  · simp; ring
  · simp

end Blurs

namespace Centred

variable (h : c.Centred b z ρ)
include h

theorem time_eq (M t) : c.time M (ρ t) = t := by
  refine Tendsto.limUnder_eq ?_
  rw [← h.map_atBot, tendsto_map'_iff]
  refine Tendsto.congr' ?_ (((h.tendsto (origin n)).add_const t).mono_right (by rw [zero_add]))
  filter_upwards [eventually_le_atBot t] with a l
  simp [Measure.real, h.green_apply l (SmoothedBallAction.isClosed_zeroAtom M).measurableSet, l,
    fun r => SmoothedBallAction.measure_zeroAtom (b.flow r) (smul_ne_zero (Real.exp_ne_zero _) h.ne_zero) M]; ring

theorem timed (M) : c.Timed M := by
  have m : StrictMonoOn (c.time M) {s | c.Atomic s} := by
    simp only [h.atomic_iff]; rintro _ ⟨t, rfl⟩ _ ⟨r, rfl⟩; simp [h.time_eq, h.mono.lt_iff_lt]
  refine ⟨m, fun A => m.continuousAt_of_image_mem_nhds A.eventually (univ_mem' fun t => ⟨_, h.atomic_iff.2 ⟨t, rfl⟩, h.time_eq M t⟩), ?_⟩
  rw [← h.map_atBot, tendsto_map'_iff]
  simpa [Function.comp_def, h.time_eq] using (h.tendsto (origin n)).neg

theorem anomaly_eq {k : ℚ} (o : k ≠ 0) : c.anomaly k = -(z * Real.log k) := by
  set l := z * Real.log k
  have A (t t') : c.upto (ρ t') (shrink k (origin n)) - c.upto (ρ t) (shrink k (origin n)) = c.upto (ρ (t' + l)) (origin n) - c.upto (ρ (t + l)) (origin n) := by
    rw [h.upto_sub, h.upto_sub, ← intervalIntegral.integral_comp_add_right]; congr with r
    rw [add_div, mul_div_cancel_left₀ _ h.pos.ne', add_comm, ← SmoothedBallAction.flow_flow, ← BlurredBall.map_smul_measure _ o,
      integral_map (continuous_const_smul k).aemeasurable (origin n).continuous.aestronglyMeasurable]
    simp only [shrink_apply o]
  have top (l) {φ : Test (Fin n) ℝ} (z : ∫ x, φ x = 0) := c.tendsto_upto_G_sub_tailPart (l := atTop) (f := fun t => ρ (t + l)) (fun _ => h.atomic_iff.2 ⟨_, rfl⟩) (fun s a =>
    have ⟨r, e⟩ := h.atomic_iff.1 a; (eventually_ge_atTop (r - l)).mono fun t g => e ▸ h.mono.monotone (by linarith)) z
  have i := integral_origin c.dim_ne_zero
  set C := c.upto (ρ 0) (shrink k (origin n)) - c.upto (ρ (0 + l)) (origin n)
  have B := tendsto_nhds_unique ((top 0 ((integral_shrink o _).trans i)).sub (top l i)) ((tendsto_const_nhds (x := C)).congr fun t => by
    rw [add_zero]; linarith [A 0 t])
  have D := tendsto_nhds_unique ((h.tendsto (shrink k (origin n))).sub ((h.tendsto (origin n)).comp (tendsto_atBot_add_const_right _ l tendsto_id)))
    ((tendsto_const_nhds (x := C + l)).congr fun t => by simp only [shrink_apply o, smul_zero, origin_zero, Function.comp_apply, id]; linarith [A 0 t])
  rw [c.tailPart_shrink_of_integral_zero k i, G_origin] at B
  rw [anomaly]; linarith

theorem z_eq : c.z = z := by
  have := h.pos
  rw [Chain.z, h.anomaly_eq two_ne_zero, neg_neg]; push_cast; rw [max_eq_left (by positivity)]; field_simp

theorem isBlurred : c.IsSmoothedChain b := ⟨h.z_eq ▸ h.pos, ρ, h.z_eq ▸ h⟩

end Centred

variable (c)

theorem sharp_or_blurred : c.fwd.BeginsSharp ∨ ∃ j, ∃ b : BlurredBall n j, c.IsSmoothedChain b := c.fwd.kind.imp_right fun ⟨j, b, z, ρ, p, q, m, l, e, k⟩ => by
  have h : c.Blurs b z ρ := ⟨p, q, m, l, fun t t' φ => by
    obtain g | g := le_total t t'
    · rw [c.upto_sub (m.monotone g), e _ _ g]
    · rw [← neg_sub, c.upto_sub (m.monotone g), e _ _ g, ← intervalIntegral.integral_symm], k⟩
  exact ⟨j, _, h.exists_centred.choose_spec.isBlurred⟩

theorem beginsSharp (h : c.z = 0) : c.fwd.BeginsSharp := c.sharp_or_blurred.resolve_right fun ⟨_, _, b⟩ => b.z_pos.ne' h

theorem exists_isBlurred (h : 0 < c.z) : ∃ j, ∃ b : BlurredBall n j, c.IsSmoothedChain b := c.sharp_or_blurred.resolve_left fun s => h.ne' s.z_eq_zero

theorem timed (M : ℕ) [NeZero M] : c.Timed M := c.sharp_or_blurred.elim (·.timed M) fun ⟨_, _, _, _, h⟩ => h.timed M

theorem zp_eq_zero_of_z_pos (h : 0 < c.z) (d) : c.zp d = 0 := by
  obtain rfl | o := eq_or_ne d 0
  · simp [zp, anomaly, shrink]
  obtain ⟨_, _, _, _, k⟩ := c.exists_isBlurred h
  rw [zp, k.anomaly_eq (mod_cast o), Rat.cast_natCast, max_eq_right (neg_nonpos.2 (by positivity))]

theorem z_mul_fibreWeight (d) : c.z * c.zp d = 0 := mul_eq_zero.2 (c.z_nonneg.eq_or_lt'.imp_right (c.zp_eq_zero_of_z_pos · d))

theorem anomaly_nat {d : ℕ} (h : d ≠ 0) : c.anomaly d = c.zp d - c.z * Real.log d := by
  obtain s | ⟨_, _, p, _, k⟩ := c.sharp_or_blurred
  · simp [s.z_eq_zero, zp, s.anomaly_nonneg h]
  · rw [c.zp_eq_zero_of_z_pos p, k.anomaly_eq (mod_cast h)]; simp

theorem fibreWeight_eq_zero {d : ℕ} (h : ¬c.leg ∣ d) : c.zp d = 0 := c.sharp_or_blurred.elim (fun s => by simp [zp, s.anomaly_eq_zero h]) fun ⟨_, _, b⟩ => c.zp_eq_zero_of_z_pos b.1 d

namespace IsSmoothedChain

variable {c}

theorem q'_ne_zero (h : c.IsSmoothedChain b) : b.q' ≠ 0 := h.2.elim fun _ h => h.ne_zero

theorem flow_measure_eq (h : c.IsSmoothedChain b) (h' : c.IsSmoothedChain b') (t) : (b.flow (t / c.z)).measure = (b'.flow (t / c.z)).measure := by
  obtain ⟨-, ρ, h⟩ := h
  obtain ⟨-, ρ', h'⟩ := h'
  obtain rfl : ρ = ρ' := funext fun t => (c.timed 1).mono.injOn (h.atomic_iff.2 ⟨t, rfl⟩) (h'.atomic_iff.2 ⟨t, rfl⟩) (by rw [h.time_eq, h'.time_eq])
  refine Integrates.ext (BlurredBall.integrable _) (BlurredBall.integrable _) fun φ => ?_
  rw [← (SmoothedBallAction.continuous_div b φ c.z).deriv_integral _ 0 t, ← (SmoothedBallAction.continuous_div b' φ c.z).deriv_integral _ 0 t]
  simp only [← h.upto_sub, ← h'.upto_sub]

theorem atom_mem_core (h : c.IsSmoothedChain b) (t : Fin j → ℚ) : vec (b.pos fun i => t i) (b.fin t) ∈ c.core :=
  h.2.elim fun _ h => c.mem_core.2 fun s a => by simpa using h.mem_stab (mt h.atomic_iff.2 a) t 0

theorem blur_mem_core (h : c.IsSmoothedChain b) (v : Fin n → ℝ) : vec (WithLp.toLp 2 (b.q' *ᵥ v)) 0 ∈ c.core :=
  h.2.elim fun _ h => c.mem_core.2 fun s a => by simpa only [SmoothedBallAction.pos_cast_zero, zero_add, map_zero] using h.mem_stab (mt h.atomic_iff.2 a) 0 v

theorem quad_pos (h : c.IsSmoothedChain b) {t : Fin j → ℚ} (ht : t ≠ 0) : 0 < b.quad fun i => t i := (b.zero_le_quad _).lt_of_ne' fun z => by
  obtain ⟨-, ρ, h⟩ := h
  obtain ⟨β, B⟩ := exists_bump_at (compl_singleton_mem_nhds (x := 0) (y := vec (b.pos fun i => t i) (b.fin t))
    fun e => ht (b.injective_fin (by simpa using congrArg finite e)))
  have k : Continuous fun a : ℝ => ∫ v, β (vec (b.pos (fun i => t i) + a • v) (b.fin t)) ∂BallForms.gauss b.q' :=
    continuous_of_dominated (fun _ => Continuous.aestronglyMeasurable (by fun_prop)) (fun _ => .of_forall fun _ => β.norm_le_seminorm 0 _) (integrable_const _)
      (.of_forall fun _ => by fun_prop)
  obtain ⟨e, big⟩ := eventually_atBot.1 <| (((k.tendsto' 0 1 (by simp [B.3 rfl])).comp Real.tendsto_exp_atBot).comp
    (tendsto_id.atBot_div_const h.pos)).eventually (eventually_ge_nhds one_half_lt_one)
  have l := (c.tendsto_upto_atBot (φ := β) (B.4 (by simp))).comp h.map_atBot.le
  refine absurd (ge_of_tendsto (b := 1 / 2) (l.sub (l.comp (tendsto_atBot_add_const_right _ (-1) tendsto_id))) ((eventually_le_atBot e).mono fun r g => ?_)) (by norm_num)
  refine le_trans (by simp) ((intervalIntegral.integral_mono_on (f := fun _ => 1 / 2) (by simp) intervalIntegrable_const
    ((SmoothedBallAction.continuous_div b β _).intervalIntegrable _ _) fun a m => (big a (m.2.trans g)).trans ?_).trans (h.upto_sub (r + -1) r β).ge)
  simpa [SmoothedBallAction.term, z] using le_hasSum (SmoothedBallAction.hasSum_term b β (a / c.z)) t fun _ _ => integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (B.1 _)

end IsSmoothedChain

end Grand.Chain
