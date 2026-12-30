import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.Main
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Poles.BandPoles
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.SpecialFibreBand
import Gln.GaussianModel.FormsAsCovers.Period.Divisors.LiesOver

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild

open Grand Real Set Filter Topology FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders NumberField IsDedekindDomain
open FormsAsCovers.Tube (ι)
open FormsAsCovers.Tests.Hecke (link)
open scoped ContDiff SchwartzMap

variable {τ : ℝ → ℝ} {ℓ σ s z z' : ℝ} {n : ℕ}

def steep (ℓ σ s : ℝ) : ℝ := exp s * (smoothTransition (60 * (s - σ + ℓ / 2) - 1) - smoothTransition (60 * (s - σ - ℓ / 2) - 1))

theorem contDiff_steep : ContDiff ℝ ∞ (steep ℓ σ) := by unfold steep; fun_prop

section
variable (l : 0.69 ≤ ℓ)
include l

theorem steep_nonneg : 0 ≤ steep ℓ σ s := mul_nonneg (exp_nonneg _) (sub_nonneg.2 (smoothTransition.monotone (by linarith)))

theorem mem_of_steep (h : steep ℓ σ s ≠ 0) : s ∈ Icc (σ - ℓ / 2 + 1 / 60) (σ + ℓ / 2 + 1 / 30) := by
  constructor <;> contrapose! h
  · rw [steep, smoothTransition.zero_of_nonpos (by linarith), smoothTransition.zero_of_nonpos (by linarith)]; simp
  · rw [steep, smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith)]; simp

theorem compact_steep : HasCompactSupport (steep ℓ σ) := .of_support_subset_isCompact isCompact_Icc fun _ => mem_of_steep l

theorem le_tsum_steep (h : IsProgression τ ℓ z z') (p : 0 ≤ z) : min (exp (σ - ℓ / 2) * z) z' ≤ ∑' t, τ t * steep ℓ σ t := by
  obtain ⟨a, k⟩ := h.support
  have m {s} (o : τ s ≠ 0) (b : σ - ℓ / 2 ≤ s) : min (exp (σ - ℓ / 2) * z) z' ≤ τ s * exp s := by
    grw [b, ← h.le o, min_mul_of_nonneg _ _ (exp_nonneg s)]
    exact le_of_eq (by simp [exp_neg, mul_comm _ (exp s)])
  obtain ⟨i, ⟨x, y⟩, -⟩ := existsUnique_add_zsmul_mem_Ico (a := ℓ) (by linarith) a (σ - ℓ / 2)
  rw [zsmul_eq_mul] at x y
  rw [tsum_eq_sum (s := {a + i * ℓ, a + (i + 1) * ℓ}) fun t ne => by_contra fun o => ne ?_, Finset.sum_pair (ne_of_lt (by linarith))]
  · rw [steep, steep, smoothTransition.zero_of_nonpos (x := 60 * (a + i * ℓ - σ - ℓ / 2) - 1) (by linarith),
      smoothTransition.one_of_one_le (x := 60 * (a + (i + 1) * ℓ - σ + ℓ / 2) - 1) (by linarith), show a + (i + 1) * ℓ - σ - ℓ / 2 = a + i * ℓ - σ + ℓ / 2 by ring]
    generalize 60 * (a + i * ℓ - σ + ℓ / 2) - 1 = t
    linarith [mul_le_mul_of_nonneg_right (m ((k _).2 ⟨i, rfl⟩) x) (smoothTransition.nonneg t),
      mul_le_mul_of_nonneg_right (m (s := a + (i + 1) * ℓ) ((k _).2 ⟨i + 1, by simp⟩) (by linarith)) (sub_nonneg.2 (smoothTransition.le_one t))]
  obtain ⟨j, rfl⟩ := (k t).1 (left_ne_zero_of_mul o)
  obtain ⟨_, _⟩ := mem_of_steep l (right_ne_zero_of_mul o)
  have : (j : ℝ) < i + 2 ∧ (i : ℝ) < j + 1 := by constructor <;> nlinarith
  obtain rfl | rfl : j = i ∨ j = i + 1 := by norm_cast at this; omega
  all_goals simp

theorem link_pos (a : σ - ℓ / 2 < s) (b : s < σ + ℓ / 2 + 0.05) : 0 < link ℓ σ s := mul_pos (exp_pos _) <| sub_pos.2 <| by
  obtain k | k := le_total s (σ + ℓ / 2)
  · exact (smoothTransition.zero_of_nonpos (by linarith)).trans_lt (smoothTransition.pos_of_pos (by linarith))
  · exact (smoothTransition.lt_one_of_lt_one (by linarith)).trans_eq (smoothTransition.one_of_one_le (by linarith)).symm

end

local notation "𝐕" => Euc (Fin n)

variable [NeZero n] {F G : 𝓢(Euc (Fin n), ℝ)}

theorem exists_terms (z : F 0 = 0) (K : ℕ) (s : ℝ) : ∃ u, Summable u ∧ ∀ σ ≤ s, ∀ O v, ‖F (node σ O v)‖ ≤ u v * exp (K * σ) := by
  obtain ⟨M, -, even, -, l⟩ := Label.exists_majorant (fun i : (Iic s × (𝐕 ≃ₗᵢ[ℝ] 𝐕)) × (Fin n → ℤ) => ι i.2) (fun i => ‖F (node i.1.1 i.1.2 i.2)‖ / exp (K * i.1.1)) fun k =>
    ⟨(1 + exp (s / n)) ^ k * Schwartz.size (k + n * K) F, fun ⟨⟨⟨σ, (l : σ ≤ s)⟩, O⟩, v⟩ => by
      have S := Schwartz.size_nonneg (k + n * K) F
      obtain rfl | o := eq_or_ne v 0
      · simp only [node_zero, z, norm_zero, zero_div, mul_zero]; positivity
      have e := norm_node (σ := σ) (O := O) v
      have a : 1 + ‖ι v‖ ≤ (1 + exp (s / n)) * (1 + ‖node σ O v‖) := by
        have : ‖ι v‖ ≤ exp (s / n) * ‖node σ O v‖ := by grw [← l]; simp [e, neg_div, exp_neg]
        linarith [exp_pos (s / n), norm_nonneg (node σ O v)]
      have b : exp (-σ / n) ≤ 1 + ‖node σ O v‖ := by grw [e, ← one_le_norm o]; simp
      dsimp only
      rw [div_eq_inv_mul _ (exp _), ← exp_neg, ← mul_neg, exp_nat_mul, ← exp_div_pow (d := n) (-σ), ← pow_mul]
      grw [a, b, ← Schwartz.apply_le_size F _ (node σ O v), mul_pow, pow_add]; simp only [mul_assoc, le_rfl]⟩
  exact ⟨_, IsPair.summable ⟨⟨M, rfl⟩, even, fun _ => rfl⟩, fun σ m O v => (div_le_iff₀ (exp_pos _)).1 (l ((⟨σ, m⟩, O), v))⟩

theorem exists_decay (p : IsPair F G) (a : F 0 = 0) (b : G 0 = 0) : ∃ C ≥ 0, ∀ σ O, |theta F σ O| ≤ C * exp (-|σ|) := by
  have k {F : 𝓢(𝐕, ℝ)} (z : F 0 = 0) (K : ℕ) : ∀ᶠ C in atTop, ∀ σ ≤ 0, ∀ O, |theta F σ O| ≤ C * exp (K * σ) := have ⟨u, s, l⟩ := exists_terms z K 0
    (eventually_ge_atTop (∑' v, u v)).mono fun _ k σ m O => (tsum_of_norm_bounded (s.hasSum.mul_right _) (l σ m O)).trans (by gcongr)
  refine ((eventually_ge_atTop 0).and ((k a 1).and (k b 2))).exists.imp fun C => .imp_right fun h σ O => ?_
  obtain l | l := le_total σ 0
  · simpa [abs_of_nonpos l] using h.1 σ l O
  · grw [p.theta_eq, abs_mul, abs_exp, h.2 _ (neg_nonpos.2 l), mul_left_comm, ← exp_add, abs_of_nonneg l]; ring_nf; rfl

set_option maxHeartbeats 800000 in
variable (n) in
theorem exists_peak (two : n ≤ 2) : ∃ F G : 𝓢(𝐕, ℝ), IsPair F G ∧ F 0 = 0 ∧ G 0 = 0 ∧ (∀ σ O, theta F σ O ≤ if |σ| < 1 / 120 then 1 else 0) ∧
    ∃ δ > 0, ∀ σ (O : 𝐕 ≃ₗᵢ[ℝ] 𝐕), |σ| < δ → ‖(O : 𝐕 →L[ℝ] 𝐕) - 1‖ < δ → 1 / 2 ≤ theta F σ O := by
  let κ : ContDiffBump (0 : ℝ) := ⟨1 / 200, 1 / 120, by simp, by norm_num⟩
  obtain ⟨F, G, p, a, b, le⟩ := Narrow.exists_minorant (d := n) (κ := κ) two ⟨κ.contDiff, fun l => κ.zero_of_le_dist (le_trans (by norm_num [κ]) (l.trans (by simp)))⟩
  obtain ⟨F, rfl⟩ := p.schwartz
  obtain ⟨G, rfl⟩ := p.symm.schwartz
  refine ⟨F, G, p, a, b, fun σ O => (le σ O).1.trans ?_, ?_⟩
  · split_ifs with l
    exacts [κ.le_one, (κ.zero_of_le_dist (by simpa [κ] using l)).le]
  obtain ⟨u, s, l⟩ := exists_terms a 0 1
  let f (x : ℝ × (𝐕 ≃ₗᵢ[ℝ] 𝐕)) : ℝ × (𝐕 →L[ℝ] 𝐕) := (x.1, x.2)
  have lim : Tendsto (fun x : _ × _ => theta F x.1 x.2) (comap f (𝓝 (0, 1))) (𝓝 (theta F 0 (.refl ..))) :=
    tendsto_tsum_of_dominated_convergence (f := fun (x : _ × _) v => F (node x.1 x.2 v)) (g := (F <| node 0 (.refl ..) ·)) s
    (fun v => by simpa [node, Function.comp_def, f] using
      ((show Continuous fun x : ℝ × (𝐕 →L[ℝ] 𝐕) => F (exp (-x.1 / n) • x.2 (ι v)) by fun_prop).tendsto (0, 1)).comp (tendsto_comap (f := f)))
    ((((continuous_fst.tendsto _).eventually_le_const (zero_lt_one' ℝ)).comap f).mono fun x m v => by simpa using l x.1 m x.2 v)
  rw [(le ..).2 (.inl fun v => ⟨v, by simp [node]⟩), κ.one_of_mem_closedBall (by simp [κ])] at lim
  obtain ⟨δ, pos, k⟩ := (Metric.nhds_basis_ball.comap f).eventually_iff.1 (lim.eventually_const_le one_half_lt_one)
  exact ⟨δ, pos, fun σ O x y => k (x := (σ, O)) (by simpa [Prod.dist_eq, f, dist_eq_norm] using And.intro x y)⟩

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [IsGauss (Fld n)] {v : HeightOneSpectrum (𝓞 (Fld n))} {c : Chain n}

variable (n) in
theorem eventually_single {M : ℝ} (M0 : 0 ≤ M) : ∀ᶠ C in atTop, ∀ ⦃c : Chain n⦄ ⦃v⦄ ⦃θ : ℝ → ℝ⦄ ⦃x⦄, c.IsFixed → 0 < c.zFin v → 0 < c.fieldMirror.zFin v →
    HasSum (fun σ => graph c σ * θ σ) x → (∀ σ, |θ σ| ≤ M * exp (-|σ|)) → letI s := log (c.fieldMirror.zFin v / c.zFin v); |x - graph c s * θ s| ≤ C * (c.zFin v * step v) := by
  classical
  obtain ⟨A, -, sum⟩ := exists_sum_le n
  filter_upwards [eventually_ge_atTop (M * A)] with C big c v θ x f a b h le
  have ℓ := step_pos (v := v)
  rw [sub_eq_neg_add, ← zero_sub]
  refine le_of_tendsto' (Tendsto.abs ((hasSum_subtype_iff_of_support_subset (s := {σ | graph c σ ≠ 0}) fun σ => mt fun z => by
    simp [Function.update_apply, show graph c σ = 0 from z]).2 (h.update _ 0))) fun t => ?_
  grw [Finset.abs_sum_le_sum_abs, ← big, ← sum c f t, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [Function.comp_apply, Function.update_apply]
  split_ifs with e
  · rw [abs_zero]; positivity
  have l : graph c σ ≤ c.zFin v * step v := le_of_not_gt fun l => e <| by
    have := (isProgression f a b).eq (min_lt_of_left_lt l)
    rw [← mul_assoc, mul_left_inj' ℓ.ne'] at this
    simp [← this, div_mul_cancel_right₀ b.ne']
  grw [abs_mul, abs_of_nonneg (graph_nonneg ..), l, le, mul_comm]

variable (l : 0.69 ≤ step v)
include l

theorem steep_leg (f : c.IsFixed) (a : 0 < c.zFin v) (b : c.fieldMirror.zFin v = 0) : band c (steep (step v) σ) = 0 := by
  obtain ⟨C, -, k⟩ := Period.Plain.exists_meet (m := n) contDiff_steep.continuous (compact_steep (σ := σ) l) v
  exact le_antisymm (by simpa [b, (mul_pos a step_pos).not_ge] using k c f) (band_nonneg _ fun _ => steep_nonneg l)

open FormsAsCovers.Infinity.Pole in
variable (σ) in
theorem exists_units : ∃ (κ : Type) (_ : Finite κ) (φ : κ → Exponent n), ∀ σ', |σ' - σ| ≤ 1 / 240 →
    (∃ A, ∀ i, n = 2 → ∃ B, ∀ c : Chain n, IsQuaternion c → c.val (φ i) ≤ depth c * (A * link (step v) σ' (spot c)) + B * (c.z + c.mirror.z)) ∧
    ∀ᶠ C in atTop, ∀ ⦃c : Chain n⦄, c.IsFixed → IsFinite c →
    (∀ i, c.val (φ i) ≤ C * band c (link (step v) σ')) ∧ letI z := c.zFin v * step v
      0 < z → C * z < band c (steep (step v) σ) → ∃ i, c.val (thetaUnit n 0) ≤ c.val (φ i) + 2 * C * z := by
  obtain ⟨F, G, p, a, b, le, δ, pos, peak⟩ := exists_peak n (le_two n)
  obtain ⟨⟨A, A0, dec⟩, ⟨M, prof⟩, B, st⟩ := And.intro (exists_decay p a b) (And.intro (decays_profile n 1) (exists_decays contDiff_steep (compact_steep (σ := σ) l) 1))
  have M0 := prof.nonneg
  let f (x : ℝ × (𝐕 ≃ₗᵢ[ℝ] 𝐕)) : ℝ × (𝐕 →L[ℝ] 𝐕) := (x.1, x.2)
  obtain ⟨t, sub, fin, cover⟩ := exists_subset_image_finite_and.1 <| Metric.finite_approx_of_totallyBounded (s := f '' {x | steep (step v) σ x.1 ≠ 0})
    (((isCompact_Icc (a := σ - step v / 2 + 1 / 60) (b := σ + step v / 2 + 1 / 30)).prod (isCompact_closedBall 0 1)).totallyBounded.subset (image_subset_iff.2 fun x m =>
      Set.mk_mem_prod (mem_of_steep l m) (mem_closedBall_zero_iff.2 x.2.toLinearIsometry.norm_toContinuousLinearMap_le))) δ pos
  have := fin.to_subtype
  refine ⟨t, this, fun i => (2 * M) • p.exponent a b i.1.1 i.1.2, fun σ' close => ?_⟩
  obtain ⟨m, m0, low⟩ := (isCompact_Icc (a := σ - step v / 2 + 1 / 120) (b := σ + step v / 2 + 5 / 120)).exists_forall_le' (a := 0)
    (Tests.Hecke.contDiff_link (ℓ := step v) (σ := σ')).continuous.continuousOn fun s k => link_pos l (by linarith [k.1, abs_le.1 close]) (by linarith [k.2, abs_le.1 close])
  have under (i : t) (s O) : 2 * M * theta F (s - i.1.1) O ≤ 2 * M / m * link (step v) σ' s := by
    have := Tests.Hecke.link_nonneg (σ := σ') (s := s) l
    grw [le]
    split_ifs with k
    · have := mem_of_steep l (sub i.2)
      grw [← low s (by constructor <;> linarith [abs_lt.1 k, this.1, this.2])]; simp [m0.ne']
    · rw [mul_zero]; positivity
  refine ⟨⟨2 * M / m, fun i two => ?_⟩, ?_⟩
  · obtain ⟨T, shape⟩ := exists_shapes two
    obtain ⟨C, -, shape⟩ := shape p a b 8 le_rfl
    refine ⟨|2 * M| * (C * exp (2 * (8 : ℕ) * |i.1.1|)), fun c q => ?_⟩
    rw [show c.val ((2 * M) • p.exponent a b i.1.1 i.1.2) = 2 * M * c.val (p.exponent a b i.1.1 i.1.2) by simp]
    exact (sub_le_iff_le_add'.1 (le_of_abs_le ((((shape i.1.1 i.1.2).order q.1).mul (2 * M)).pole q))).trans (add_le_add (mul_le_mul_of_nonneg_left (under i ..) (depth_nonneg c)) le_rfl)
  filter_upwards [eventually_ge_atTop (2 * M / m), eventually_single n M0, eventually_single n st.nonneg,
    eventually_all.2 fun i : t => eventually_single n (M := 2 * M * A * exp |i.1.1|) (by positivity)] with C big one two three c fix finite
  have sum (i : t) : HasSum (fun s => graph c s * (2 * M * theta F (s - i.1.1) ((angle (square c) s).trans i.1.2.symm))) (c.val ((2 * M) • p.exponent a b i.1.1 i.1.2)) := by
    simpa [mul_left_comm (2 * M)] using (p.hasSum_val a b i.1.1 i.1.2 fix finite).mul_left (2 * M)
  have has {ψ} (k : Continuous ψ) (s : HasCompactSupport ψ) : HasSum (fun s => graph c s * ψ s) (band c ψ) := have ⟨C, _, l⟩ := exists_le_profile (le_two n) k s
    (((hasSum_thetaUnit fix finite 0).summable.mul_left C).of_norm_bounded fun s => by
      have := graph_nonneg c s; grw [norm_mul, norm_of_nonneg this, norm_eq_abs, l, sub_zero, mul_left_comm]).hasSum
  refine ⟨fun i => hasSum_le (fun s => ?_) (sum i) ((has Tests.Hecke.contDiff_link.continuous (Tests.Hecke.hasCompactSupport_link l)).mul_left C), fun z lt => ?_⟩
  · have := graph_nonneg c s; have := Tests.Hecke.link_nonneg (σ := σ') (s := s) l
    grw [under, big, mul_left_comm]
  have z₀ := pos_of_mul_pos_left z step_pos.le
  have z' : 0 < c.fieldMirror.zFin v := (Chain.zFin_nonneg ..).lt_of_ne' fun e => lt.not_ge (by grw [steep_leg l fix z₀ e, ← big]; positivity)
  replace one := one fix z₀ z' (hasSum_thetaUnit fix finite 0) (by simpa using prof.abs_le)
  replace two := two fix z₀ z' (has contDiff_steep.continuous (compact_steep l)) (by simpa using st.abs_le)
  replace three i := three i fix z₀ z' (sum i) fun s => by
    grw [abs_mul, abs_of_nonneg (a := 2 * M) (by positivity), dec, mul_assoc _ (exp _), ← exp_add, ← mul_assoc]; gcongr; linarith [abs_sub_abs_le_abs_sub s i.1.1]
  generalize log _ = s at one two three
  obtain ⟨i, mem, near⟩ := mem_iUnion₂.1 (biUnion_image (f := f) ▸ cover ⟨(s, angle (square c) s), fun e => lt.not_ge (le_of_abs_le (by simpa [e] using two)), rfl⟩)
  obtain ⟨x, y⟩ := max_lt_iff.1 (Prod.dist_eq.ge.trans_lt (Metric.mem_ball.1 near))
  rw [dist_eq_norm] at y
  have := peak (s - i.1) ((angle (square c) s).trans i.2.symm) x <| y.trans_le' <| (ContinuousLinearMap.opNorm_ext _ _ fun w => by simp [← i.2.norm_map (i.2.symm _ - w), f]).le
  exact ⟨⟨i, mem⟩, by
    have k : profile n (s - 0) ≤ M := (le_of_abs_le (prof.abs_le _)).trans (mul_le_of_le_one_right M0 (by simp))
    nlinarith [abs_le.1 one, abs_le.1 (three ⟨i, mem⟩), graph_nonneg c s, mul_nonneg (graph_nonneg c s) M0]⟩

end FormsAsCovers.Summit.Far.Wild
