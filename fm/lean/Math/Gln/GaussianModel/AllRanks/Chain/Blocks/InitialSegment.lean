import Gln.GaussianModel.AllRanks.Chain.Blocks.BallsAndGaps
import Gln.GaussianModel.AllRanks.Chain.Blocks.Smoothed
import Gln.GaussianModel.AllRanks.Chain.Blocks.Defs

noncomputable section

namespace Grand.Chain.Blocks

open MeasureTheory Filter Topology 𝔸 Set Real BallForms
open scoped ENNReal

variable {n : ℕ} {S : Radii n} {K : Set (Fin n → 𝔸)} {f : (Fin n → 𝔸) → ℝ}

theorem exists_weight_le {κ : Type} [Fintype κ] (m) {δ : ℝ} (p : 0 < δ) : ∃ D > 0, ∀ r ≤ 0, ∀ x : Euc κ, δ ≤ ‖x‖ → weight m r x ≤ exp r * D * weight 0 0 x := by
  refine ⟨_, exp_pos ((m + 1) ^ 2 / (8 * π * δ ^ 2)), fun r l x h => ?_⟩
  simp only [weight, ← exp_add, exp_le_exp, mul_zero, exp_zero]
  have a : -(m + 1) * r - 2 * π * r ^ 2 * ‖x‖ ^ 2 ≤ (m + 1) ^ 2 / (8 * π * δ ^ 2) := by
    grw [← h, le_div_iff₀ (by positivity)]; linarith [sq_nonneg (m + 1 + 4 * π * δ ^ 2 * r)]
  linarith [mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg (x := -2 * r) (by linarith)) (by positivity : 0 ≤ π * ‖x‖ ^ 2),
    mul_nonpos_of_nonpos_of_nonneg l (by positivity : 0 ≤ π * ‖x‖ ^ 2)]

namespace Graph.First

variable {γ : Graph (Fin n)}

theorem exists_le_arg (h : γ.First) (k : IsCompact K) {U} (o : U ∈ 𝓝 0) : ∃ δ > 0, ∀ z ∈ γ.H, pt z ∈ K → z ∉ U → δ ≤ ‖arg z‖ := by
  have c := ((((isCompact_closedBall (0 : Euc (Fin γ.ℓ)) 1).prod k).image continuous_pair).inter_left γ.haar.isClosed).diff (isOpen_interior (s := U))
  obtain ⟨δ, p, l⟩ := c.exists_forall_le' continuous_arg.norm.continuousOn fun z m =>
    norm_pos_iff.2 fun e => m.2 (h.injective z m.1.1 e ▸ mem_interior_iff_mem_nhds.2 o)
  exact ⟨min 1 δ, by positivity, fun z m a b => min_le_iff.2 ((le_total ..).imp_right fun s =>
    l z ⟨⟨m, _, ⟨mem_closedBall_zero_iff.2 s, a⟩, pair_arg (γ.waste_eq m)⟩, fun i => b (interior_subset i)⟩)⟩

theorem eventually_sheet (γ : Graph (Fin n)) : ∀ᶠ z in 𝓝 0, z ∈ γ.H → z ∈ sheet γ.H :=
  have ⟨_, p, s⟩ := (eventually_mem_realPart γ.haar.isClosed 1).exists_gt
  mem_of_superset (box_mem_nhds p one_ne_zero) fun z b m => ⟨s z m b, b.2⟩

theorem exists_norm_le (h : γ.First) : ∃ C ≥ 0, ∀ z ∈ sheet γ.H, ‖real (pt z)‖ ≤ C * ‖arg z‖ := by
  obtain ⟨A, W, -, r, -, sq⟩ := exists_frame _ _ h.real_eq_zero
  let L := (part .inr ∘ₗ A).toContinuousLinearMap
  refine ⟨‖L‖, norm_nonneg _, fun z m => ?_⟩
  obtain ⟨v, e : A v = real z⟩ := r.ge m.1
  change ‖part .inr (real z)‖ ≤ _ * ‖part .inl (real z)‖
  rw [← e, show ‖part .inl (A v)‖ = ‖v‖ by simpa using sq v 0 W.zero_mem]; exact L.le_opNorm v

theorem lintegral_arg (h : γ.First) : ∃ C ≠ ∞, ∀ r, ∫⁻ z in sheet γ.H, .ofReal (weight γ.m r (arg z)) * ‖arg z‖ₑ ∂γ.μ = .ofReal (exp r) * C := by
  obtain ⟨A, W, i, r, -, sq⟩ := exists_frame _ _ h.real_eq_zero
  obtain ⟨c, -, e⟩ := γ.haar.lintegral_sheet h.eq_zero i r
  let d := Module.finrank ℝ (realPart γ.H)
  refine ⟨.ofReal c * ∫⁻ v : Euc (Fin d), ‖v‖ₑ ∂gauss 1, ENNReal.mul_ne_top (by simp) ProbabilityTheory.IsGaussian.integrable_id.2.ne, fun r => ?_⟩
  have a (v) : ‖arg (vec (A v) 0)‖ = ‖v‖ := by simpa using! sq v 0 W.zero_mem
  have := lintegral_weight (d := d) r measurable_enorm
  simp only [enorm_smul, lintegral_const_mul _ measurable_enorm, enorm_of_nonneg (exp_pos r).le] at this
  rw [e _ (by fun_prop), mul_left_comm, ← this, h.m_eq]; simp only [weight, ← ofReal_norm, a, d]

theorem lintegral_le (h : γ.First) (c : Continuous f) (k : IsCompact K) {C} (b : ∀ᶠ z in 𝓝 0, z ∈ γ.H → pt z ∈ K → ‖f (pt z)‖ ≤ C * ‖arg z‖) :
    ∃ A ≠ ∞, ∀ t, ∫⁻ x in K, ‖f x‖ₑ ∂γ.shell t 0 ≤ A := by
  obtain ⟨δ, p, far⟩ := h.exists_le_arg k (b.and (eventually_sheet γ))
  obtain ⟨D, d, le⟩ := exists_weight_le (κ := Fin γ.ℓ) γ.m p
  obtain ⟨B, bd⟩ := k.exists_bound_of_continuousOn c.continuousOn
  obtain ⟨β, one⟩ := exists_bump k isOpen_univ (subset_univ _)
  obtain ⟨E, fin, e⟩ := h.lintegral_arg
  let I := ∫⁻ z, ENNReal.ofReal (D * B * (weight 0 0 (arg z) * β (pt z))) ∂γ.μ
  have : I ≠ ∞ := ((γ.integrable_weight 0 0 β).const_mul _).lintegral_lt_top.ne
  refine ⟨(∫⁻ r in Iic 0, .ofReal (exp r)) * (I + .ofReal C * E), ENNReal.mul_ne_top (integrableOn_exp_Iic 0).lintegral_lt_top.ne (by finiteness), fun t => ?_⟩
  rw [← lintegral_indicator k.measurableSet, γ.lintegral_shell (.indicator (by fun_prop) k.measurableSet), ← lintegral_mul_const _ (by fun_prop)]
  refine (setLIntegral_mono' measurableSet_Ioc fun r m => ?_).trans (lintegral_mono_set Ioc_subset_Iic_self)
  rw [mul_add, mul_left_comm, ← e, ← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp), ← lintegral_indicator IsHaar.measurableSet_sheet,
    ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono_ae (γ.haar.ae_mem.mono fun z i => ?_)
  by_cases a : pt z ∈ K
  swap; · simp [a]
  rw [indicator_of_mem a, ← ofReal_norm]
  obtain ⟨x, y⟩ | l := or_iff_not_imp_left.2 (far z i a)
  · refine le_add_left ?_
    grw [indicator_of_mem (y i), x i a, ENNReal.ofReal_mul' (norm_nonneg _), ofReal_norm, mul_left_comm]
  · refine le_add_right ?_
    have := weight_pos 0 0 (arg z)
    grw [← ENNReal.ofReal_mul' (norm_nonneg _), le r m.2 _ l, bd _ a, one.3 a]
    rw [← ENNReal.ofReal_mul (exp_pos r).le, mul_one]; exact ENNReal.ofReal_le_ofReal (by linarith)

end Graph.First

theorem integrableOn_early (c : Continuous f) (k : IsCompact K) {t} (i : IntegrableOn f K (S.early t)) (s) : IntegrableOn f K (S.early s) :=
  IntegrableOn.mono_measure (S.early_add (le_max_right s t) ▸ i.add_measure (c.continuousOn.integrableOn_compact k)) (S.early_mono (le_max_left s t))

theorem Covered.begins_of (h : Covered S) (kind : S.BeginsSharp ∨ S.BeginsBlurred) (a : ∀ K, IsCompact K → 0 ∉ K → ∃ s, IntegrableOn (fun _ => (1 : ℝ)) K (S.early s))
    (b : ∀ K, IsCompact K → ∃ s, IntegrableOn (fun x => ‖real x‖) K (S.early s)) : S.Begins :=
  ⟨kind, fun s t => (h.transform s t).choose_spec.bounded, fun s k z => (a _ k z).elim fun _ i => by simpa using integrableOn_early continuous_const k i s,
    fun s k => (b _ k).elim fun _ i => integrableOn_early (by fun_prop) k i s⟩

namespace Gap.Thin

variable {g : Gap S}

theorem q'_ne_zero (h : g.Thin) (cov : Covered S) (z : n ≠ 0) {j c} {b : BlurredBall n j} (p : 0 < c) (e : ∀ r, g.ball r = ENNReal.ofReal c • (b.flow r).measure) :
    b.q' ≠ 0 := fun q => by
  have key (r) : (b.flow r).measure = .sum fun t : Fin j → ℚ =>
      ENNReal.ofReal (exp (-π * (b.flow r).quad fun i => t i)) • Measure.dirac (vec (b.pos fun i => t i) (b.fin t)) := by
    rw [BlurredBall.measure, show (b.flow r).q' = 0 by simp [BlurredBall.flow, flow, q], gauss_zero]
    simp only [Measure.map_dirac, add_zero]; rfl
  have onto (s) : s ∈ range g.ρ := not_not.1 fun m => by
    obtain ⟨s, -, -, top⟩ := h.above m
    obtain ⟨L, -, l⟩ := g.exists_length_le (isCompact_singleton (x := 0)) (c := .ofReal c) (by positivity) (g.ρ 0) s
    refine l L (by simp) (top _) fun r _ => ?_
    rw [e, key]
    exact le_mul_of_one_le_right' (le_trans (by simp [quad, ← Pi.zero_def]) (Measure.le_sum _ 0 _))
  obtain ⟨ξ, ne, kill⟩ := exists_character z b
  refine ne (cov.spans fun s t => ?_)
  obtain l | l := le_total t s
  · simp [S.eq_zero l]
  obtain ⟨s, rfl⟩ := onto s
  obtain ⟨t, rfl⟩ := onto t
  rw [g.green_eq (g.mono.le_iff_le.1 l), ae_iff, g.shell_apply (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet]
  simp [e, key, Measure.sum_apply_of_countable, kill]

theorem begins (h : g.Thin) (cov : Covered S) (z : n ≠ 0) : S.Begins := by
  have first : g.First := ⟨h.1, h.injective cov⟩
  have int {f : _ → ℝ} {K C} (c : Continuous f) (k : IsCompact K) (b : ∀ᶠ z in 𝓝 0, z ∈ g.H → pt z ∈ K → ‖f (pt z)‖ ≤ C * ‖arg z‖) :
      ∃ s, IntegrableOn f K (S.early s) := by
    obtain ⟨A, a, l⟩ := first.lintegral_le c k b
    refine ⟨g.ρ 0, c.aestronglyMeasurable, lt_of_le_of_lt ?_ a.lt_top⟩
    simp only [← lintegral_indicator k.measurableSet] at l ⊢
    refine le_of_tendsto' (S.tendsto_lintegral_early _ _) fun s => ?_
    obtain ⟨t, x⟩ := h.exists_lt s
    exact (lintegral_mono' (g.green_eq (min_le_right t 0) ▸ S.green_mono ((g.mono.monotone inf_le_left).trans x.le) le_rfl) le_rfl).trans (l _)
  refine cov.begins_of (.inr ?_) (fun K k z => int (C := 0) continuous_const k ?_) fun K k => ?_
  · obtain ⟨j, b, c, p, e⟩ := first.exists_blurred
    have r : range (fun t => g.ρ (t / c)) = range g.ρ := (Equiv.divRight₀ c p.ne').surjective.range_comp g.ρ
    refine ⟨j, b, c, fun t => g.ρ (t / c), p, h.q'_ne_zero cov z p e, g.mono.comp (strictMono_id.div_const p), r ▸ ?_, fun t t' l φ => ?_, r ▸ fun s m t t' => ?_⟩
    · rintro _ s l ⟨t, rfl⟩
      exact not_not.1 fun m => have ⟨_, _, x, y⟩ := h.above m; (g.mono (lt_add_one t)).not_ge ((y _).trans (x.trans l))
    · rw [g.green_eq (by gcongr), g.integral_shell φ.continuous (by gcongr) (g.integrates_shell ..),
        intervalIntegral.integral_comp_div (fun r => ∫ x, φ x ∂(b.flow r).measure) p.ne']
      simp [e, p.le]
    obtain ⟨a, ball, x, y⟩ := h.above m
    filter_upwards [ae_mono (S.green_mono le_rfl (y _)) (ball.1 _)] with u i a b l using i a b (x.trans l)
  · filter_upwards [(continuous_pt.tendsto' 0 0 rfl).eventually_mem (k.isClosed.compl_mem_nhds z)] with _ a _ b using (a b).elim
  obtain ⟨C, -, l⟩ := first.exists_norm_le
  exact int (by fun_prop) k ((Graph.First.eventually_sheet _).mono fun z s m _ => (norm_norm _).trans_le (l z (s m)))

end Gap.Thin

theorem Covered.begins (h : Covered S) (z : n ≠ 0) : S.Begins := by
  by_cases! thin : ∃ g : Gap S, g.Thin
  · exact thin.elim fun g t => t.begins h z
  have ball (s) : ∃ b ≤ s, IsBall S b := by
    obtain b | ⟨g, t, rfl⟩ := h.cover s
    · exact ⟨s, le_rfl, b⟩
    obtain ⟨a, l⟩ : ∃ a, ∀ t, a ≤ g.ρ t := by simpa using mt (g.thin_of_first h) (thin g)
    have lt (t) := (l _).trans_lt (g.mono (sub_one_lt t))
    obtain ⟨b, i, o⟩ := g.ends (s := a) fun ⟨t, e⟩ => (lt t).ne' e
    exact ⟨b, o.elim (·.1.trans (l t)) (·.2 t), i⟩
  have avoid {K} (k : IsCompact K) (z : 0 ∉ K) : ∃ s, (∀ᵐ x ∂S.early s, x ∈ S.stab s) ∧ ∀ x ∈ S.stab s, x ∉ K := by
    obtain ⟨s, d⟩ := k.elim_directed_cover (fun s => (S.stab s : Set (Fin n → 𝔸))ᶜ) (fun s => (isClosed_stab h.transform s).isOpen_compl)
      (fun x m => mem_iUnion.2 (not_forall.1 fun a => z (h.free a ▸ m))) (Antitone.directed_le fun _ _ l => compl_subset_compl.2 fun _ m a b k => m a b (l.trans k))
    obtain ⟨t, l, b⟩ := ball s
    exact ⟨t, Measure.ae_sum_iff.2 fun k => ae_mono (S.green_mono le_rfl (by simp)) (b.1 _), fun x m i => d i fun a b k => m a b (l.trans k)⟩
  refine h.begins_of (.inl fun s => (h.cover s).symm.imp_left fun ⟨g, t, e⟩ p pp => (g.hasLineAt (thin g) pp).mono (e ▸ iInf_le _ t))
    (fun K k z => (avoid k z).imp fun s a => .of_measure_zero (measure_eq_zero_iff_ae_notMem.2 (a.1.mono a.2))) fun K k => ?_
  obtain ⟨R, p, r⟩ := (k.image continuous_real).isBounded.exists_pos_norm_le
  obtain ⟨N, l⟩ := (eventually_subset_lattice (k.image continuous_finite)).exists
  obtain ⟨s, a, d⟩ := avoid ((isCompact_box (2 * R) (N : ℚ)⁻¹).inter_right (isClosed_le (continuous_const (y := R)) continuous_real.norm)) (by simp [p])
  refine ⟨s, (integrable_zero ..).congr ((ae_restrict_iff' k.measurableSet).2 (a.mono fun x m i => (norm_nonneg _).eq_of_not_lt fun q => ?_))⟩
  have e (k : ℕ) : ‖real (k • x)‖ = k * ‖real x‖ := by rw [map_nsmul, RCLike.norm_nsmul ℝ, nsmul_eq_mul]
  refine d _ (nsmul_mem m ⌈R / ‖real x‖⌉₊) ⟨⟨?_, nsmul_mem (l _ ⟨x, i, rfl⟩) _⟩, ((div_le_iff₀ q).1 (Nat.le_ceil _)).trans (e _).ge⟩
  grw [e, Nat.ceil_lt_add_one (by positivity), add_mul, div_mul_cancel₀ _ q.ne']
  linarith [r _ ⟨x, i, rfl⟩]

end Grand.Chain.Blocks
