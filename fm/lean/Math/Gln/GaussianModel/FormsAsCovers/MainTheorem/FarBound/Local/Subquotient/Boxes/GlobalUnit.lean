import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Signs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.HalfBall.ThetaUnitSeries
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.AnalysisAtInfinity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Moments.BandIntersections

noncomputable section

namespace FormsAsCovers.Summit.Far.Boxes.Radial

open Grand Grand.𝔸 Grand.Chain Real Set Filter FormsAsCovers.Tube FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders NumberField FormsAsCovers.Infinity.Pole
open scoped SchwartzMap

variable {n : ℕ} [NeZero n] {c : Chain n} {f ψ : ℝ → ℝ} {ε M W : ℝ}

theorem exists_dilate_le {F : 𝓢(Euc (Fin n), ℝ)} {a : ℝ} (pos : 0 < a) (e : ⇑F = fun x => seed (a • x)) :
    ∃ C ≥ 0, ∀ ⦃c : Chain n⦄, Turns c → c.z = 0 → c.mirror.z ≠ 0 → |c.G (Test.cell F 0 1)| ≤ C * c.mirror.z := by
  have p := (isPair_seed (d := n)).dilate pos
  have q := ((isPair_gauss (d := n)).sub (isPair_gauss.dilate two_pos)).dilate pos
  obtain ⟨G, k⟩ := q.schwartz
  rw [← k] at q
  rw [← e] at p
  have L := log_pos one_lt_two
  refine ⟨|2 ^ n * ∫ x, Test.cell G 0 1 x| * log 2, by positivity, fun c h z z' => ?_⟩
  have none (σ) : densityTime c σ = 0 := by_contra fun k => z' ((c.mirror_z_eq_zero (inTube_of_mem (densityTime_ne_zero.1 k).some_mem)).2 z)
  have zero {φ : Test (Fin n) ℝ} (a : ∀ x, real x = 0 → φ x = 0) (b : ∀ ξ ∈ perp c.core, Test.mirror φ ξ = 0) : c.G φ = 0 := by
    have m (t) : c.mass 1 t φ = 0 := (em (t ∈ c.times 1)).elim (fun T => MeasureTheory.integral_eq_zero_of_ae ((c.ae_mem_group 1 z t).mono fun x m =>
      a x (h.real_eq_zero z none (c.atomic_radius T) (c.group_of_mem T ▸ m)))) (c.mass_of_notMem 1 · φ)
    simp [c.G_eq (φ := φ) 1 0 (by simpa using b 0 (zero_mem _)), before, m, a, second_half_eq_zero b]
  by_cases l : HasRealLine c.core
  · rw [zero (fun x o => by simp [Test.cell_apply, o, e]) fun ξ m => by simp [p.mirror_apply, h.perp_real l m], abs_zero]
    exact mul_nonneg (by positivity) c.mirror.z_nonneg
  have two : (2⁻¹ : ℚ) ≠ 0 := by simp
  have := zero (φ := Test.cell F 0 1 - (2 ^ n : ℝ) • (shrink 2⁻¹ (Test.cell G 0 1) - Test.cell G 0 1))
    (fun x o => by simp [shrink_apply two, Test.cell_apply, o, e, k]) fun ξ m => by
      simp only [map_sub, Test.mirror.map_smul, mirror_shrink two, inv_inv, Test.sub_apply, Test.smul_apply, shrink_apply two_ne_zero, p.mirror_apply, q.mirror_apply, real_two]
      by_cases o : finite ξ ∈ 𝔸.lattice (Fin n) 1 <;> simp only [h.double l m, o] <;> simp [seed, smul_comm a⁻¹ (2 : ℝ)]
      field_simp; ring
  have neg : c.mirror.anomaly 2 ≤ 0 := le_of_not_ge fun l => z' (by simp [Chain.z, l])
  simp only [map_sub, map_smul, c.G_shrink two, cell_zero, k, smul_zero, gauss_zero, anomaly_inv, sub_eq_zero] at this
  rw [Chain.z, max_eq_left (neg_nonneg.2 neg), mul_assoc, mul_div_cancel₀ _ L.ne', ← abs_of_nonpos neg, ← abs_mul, this]
  exact le_of_eq (congrArg _ (by rw [smul_eq_mul]; ring))

theorem nonneg_of_order [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [IsGauss (Fld n)] (h : IsOrder c f M W) (p : 0 ≤ f) (k : IsFinite c ∨ IsQuaternion c) :
    0 ≤ W + M * (c.z + c.mirror.z) :=
  k.elim (fun k => by simpa [k.1, k.2] using (h.finite k).nonneg fun σ => mul_nonneg (graph_nonneg c σ) (p σ))
    fun k => by linarith [(abs_le.1 (h.pole k)).1, mul_nonneg (depth_nonneg c) (p (spot c))]

theorem exists_single (two : n ≤ 2) (m : f ∈ translates n) (p : 0 < ε) (big : ∀ σ, ε / 2 * profile n σ ≤ ψ σ → profile n σ ≤ f σ) {K} (k : IsCompact K) : ∃ C ≥ 0, ∀ σ ∈ K,
    ∀ ⦃g e τ y : ℝ⦄, 0 ≤ g → |τ - g * profile n σ| ≤ e → |y - g * f σ| ≤ e → ε * τ ≤ g * ψ σ + e → τ ≤ y + C * e := by
  have cont := (decays_profile n 0).choose_spec.continuous
  obtain ⟨B, h⟩ := k.bddAbove_image ((cont.sub (continuous_of_mem m)).div cont fun σ => (profile_pos two σ).ne').continuousOn
  refine ⟨2 + |B| * (2 * (1 + ε) / ε), by positivity, fun σ i g e τ y g0 a b l => ?_⟩
  have e0 := (abs_nonneg _).trans a
  rw [abs_le] at a b
  obtain large | small := le_total (ε / 2 * profile n σ) (ψ σ)
  · linarith [mul_le_mul_of_nonneg_left (big σ large) g0, show 0 ≤ |B| * (2 * (1 + ε) / ε) * e by positivity]
  have tiny : g * profile n σ ≤ 2 * (1 + ε) / ε * e := by
    rw [div_mul_eq_mul_div, le_div_iff₀ p]; linarith [mul_le_mul_of_nonneg_left small g0, mul_le_mul_of_nonneg_left a.1 p.le]
  have ratio : profile n σ - f σ ≤ |B| * profile n σ := (div_le_iff₀ (profile_pos two σ)).1 ((h ⟨σ, i, rfl⟩).trans (le_abs_self B))
  linarith [mul_le_mul_of_nonneg_left ratio g0, mul_le_mul_of_nonneg_left tiny (abs_nonneg B)]

section

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [IsGauss (Fld n)]

variable (n) in
theorem exists_leg (t) : ∃ C ≥ 0, ∀ ⦃c : Chain n⦄, c.IsFixed → c.z = 0 ∨ c.mirror.z = 0 → ¬IsFinite c → |c.val (thetaUnit n t)| ≤ C * (c.z + c.mirror.z) := by
  have p : IsPair (seedMap n) (seedMap n) := by simpa using isPair_seed
  choose C C0 h using fun t => exists_dilate_le (F := GraphBandOrders.moved (seedMap n) t (.refl ..)) (exp_pos (t / n)) (by ext; simp; rfl)
  have A := C0 t; have B := C0 (-t)
  refine ⟨C t + C (-t) / exp t, by positivity, fun c f z no => ?_⟩
  rw [show c.val (thetaUnit n t) = (square c).G (Test.cell (GraphBandOrders.moved (seedMap n) t (.refl ..)) 0 1) by
    simp [thetaUnit, IsPair.exponent, square, smul_G, (p.moved t _).integral_cell]]
  obtain z | z := z
  · refine (h t (turns f) (by simpa) (by simpa [IsFinite, z] using no)).trans ?_
    exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (by simp [z]) (z_nonneg _) (by positivity)
  have := h (-t) (turns_mirror f) (by simpa) (by simpa [IsFinite, z] using no)
  rw [mirror_G, (p.moved (-t) _).mirror, neg_neg, show Test.cell (exp t • GraphBandOrders.moved (seedMap n) t (.refl ..)) 0 1 = exp t • Test.cell (GraphBandOrders.moved (seedMap n) t (.refl ..)) 0 1 by
    ext; simp [Test.cell_apply], map_smul, smul_eq_mul, abs_mul, abs_exp, ← le_div_iff₀' (exp_pos t), mul_div_right_comm] at this
  exact this.trans (mul_le_mul (le_add_of_nonneg_left A) (by simp [z]) (z_nonneg _) (by positivity))

theorem exists_unit (two : n = 2) (m : f ∈ translates n) : ∃ φ : Exponent n, ∃ M ≥ 0, ∀ ⦃c : Chain n⦄, c.IsFixed →
    IsOrder c f M (c.val φ) ∧ (c.z = 0 ∨ c.mirror.z = 0 → ¬IsFinite c → |c.val φ| ≤ M * (c.z + c.mirror.z)) := by
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨⟨t, rfl⟩, A, -, a⟩ := And.intro m (exists_isOrder_theta two)
    obtain ⟨B, B0, b⟩ := exists_leg n t
    exact ⟨thetaUnit n t, max _ B, le_max_of_le_right B0, fun c f => ⟨(a t c f).mono (le_max_left ..), fun z no => (b f z no).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (add_nonneg c.z_nonneg c.mirror.z_nonneg))⟩⟩
  | zero => exact ⟨0, 0, le_rfl, fun c _ => by simpa using! IsOrder.zero⟩
  | add _ _ _ _ p q =>
    obtain ⟨⟨φ, A, A0, a⟩, χ, B, B0, b⟩ := And.intro p q
    refine ⟨φ + χ, A + B, by positivity, fun c f => ?_⟩
    rw [map_add, add_mul]
    exact ⟨(a f).1.add (b f).1, fun z no => (abs_add_le ..).trans (add_le_add ((a f).2 z no) ((b f).2 z no))⟩
  | smul r _ _ p =>
    obtain ⟨φ, A, A0, a⟩ := p
    refine ⟨r • φ, |r| * A, by positivity, fun c f => ?_⟩
    rw [show c.val (r • φ) = r * c.val φ by simp [val_apply], abs_mul, mul_assoc]
    exact ⟨(a f).1.mul r, fun z no => mul_le_mul_of_nonneg_left ((a f).2 z no) (abs_nonneg r)⟩

theorem eventually_node (two : n = 2) (m : f ∈ translates n) (cont : Continuous ψ) (compact : HasCompactSupport ψ) (p : 0 < ε)
    (big : ∀ σ, ε / 2 * profile n σ ≤ ψ σ → profile n σ ≤ f σ) (v) {δ} (q : 0 < δ) : ∀ᶠ M in atTop, ∀ ⦃c : Chain n⦄ ⦃y⦄, c.IsFixed → IsFinite c → 0 < c.zFin v →
      HasSum (fun σ => graph c σ * f σ) y → ε * c.val (thetaUnit n 0) + δ * (c.zFin v + c.fieldMirror.zFin v) ≤ band c ψ → c.val (thetaUnit n 0) ≤ y + M * c.zFin v := by
  obtain ⟨⟨A, a⟩, B, b⟩ := And.intro (decays_profile n 1) (exists_decays m)
  obtain ⟨D, D0, below⟩ := exists_le_profile (d := n) two.le cont compact
  obtain ⟨C, ⟨⟨first, second⟩, third⟩, C0⟩ := ((((Wild.eventually_single n a.nonneg).and (Wild.eventually_single n b.nonneg)).and
    (Wild.eventually_single n (mul_nonneg D0 a.nonneg))).and (eventually_ge_atTop 0)).exists
  obtain ⟨E, E1, meet⟩ := Period.Plain.exists_meet (m := n) cont compact v
  have ℓ := step_pos (v := v)
  obtain ⟨F, -, single⟩ := exists_single two.le m p big (compact.union (isCompact_Icc (a := log (min (step v) δ / (E * step v))) (b := log (C * step v / δ))))
  filter_upwards [eventually_ge_atTop (F * C * step v)] with M large c y fixed fin z sum le
  have theta := hasSum_thetaUnit fixed fin 0
  simp only [sub_zero] at theta
  have τ0 := mul_nonneg p.le (theta.nonneg fun σ => mul_nonneg (graph_nonneg c σ) (profile_pos two.le σ).le)
  have legs := And.intro (mul_pos q z) (mul_nonneg q.le (c.fieldMirror.zFin_nonneg v))
  have low : min (step v) δ * c.zFin v ≤ c.fieldMirror.zFin v * (E * step v) :=
    (min_mul_of_nonneg _ _ z.le).trans_le ((min_le_min (mul_comm ..).le (by linarith)).trans ((meet c fixed).trans_eq (mul_left_comm ..)))
  have z' : 0 < c.fieldMirror.zFin v := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) low) (by positivity)
  have near := le_of_abs_le <| third (θ := ψ) (x := band c ψ) fixed z z' (Summable.hasSum (not_not.1 fun no => by linarith [show band c ψ = 0 from tsum_eq_zero_of_not_summable no]))
    fun σ => (below σ).trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (le_of_abs_le (a.abs_le σ)) D0)
  refine (single _ (or_iff_not_imp_left.2 fun out => ⟨?_, ?_⟩) (graph_nonneg ..) (first fixed z z' theta (by simpa using a.abs_le)) (second fixed z z' sum (by simpa using b.abs_le))
    (by linarith)).trans (by linarith [mul_le_mul_of_nonneg_right large z.le])
  · exact log_le_log (by positivity) ((div_le_div_iff₀ (by positivity) z).2 low)
  · rw [image_eq_zero_of_notMem_tsupport out] at near
    exact log_le_log (by positivity) ((div_le_div_iff₀ z q).2 (by linarith))

theorem mul_neg_log_finitePlace_le (fixed : c.IsFixed) (z : c.z = 0) {m : ℕ} (m0 : m ≠ 0) (v) : c.zFin v * -log (FinitePlace.mk v (m : Fld n)) ≤ c.zp m := by
  obtain rfl | ne := eq_or_ne v c.prime
  exacts [(mul_neg ..).trans_le (Horoball.primeOrder_eq_neg_mul_log fixed z m0).ge, by simp [zFin, ne, zp]]

end

variable {P : Type} [Limit.Divisors P] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]

structure IsGlobal (c : P → Chain (base n)) (V : P → ℝ) (S : Finset ℕ) (ε : ℝ) (y : P → ℝ) : Prop where
  le : ∃ M ≥ 0, ∀ p, y p ≤ M * (max (V p) 0 + ((c p).z + (c p).mirror.z + ∑ m ∈ S, (c p).zp m))
  pole : ∀ᶠ M in atTop, ∀ p, letI τ := (c p).val (thetaUnit _ 0); 0 < (c p).z → 0 < V p → ε * τ ≤ V p → τ ≤ y p + M * (c p).z
  prime (m : ℕ) : m ≠ 0 → ∀ᶠ M in atTop, ∀ p, letI τ := (c p).val (thetaUnit _ 0)
    0 < (c p).zp m → 0 < V p → ε * (τ + (c p).zp m + (c p).mirror.zp m) ≤ V p → τ ≤ y p + M * (c p).zp m

set_option maxHeartbeats 800000 in
theorem exists_capped {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) {N o r η} {V : P → ℝ} {pr : P → Pair n} {A : Exact.TubeFamily N pr r} (h : A.IsBand o ψ V)
    (bell : Near.IsBell η ψ) (pos : 0 < ε) : ∃ φ : Exponent (base n),
      Scales.IsCapped (pr · |>.det) (fun p => (pr p).det.val φ) ∧ IsGlobal (pr · |>.det) V {N, A.d} ε fun p => (pr p).det.val φ := by
  have e : base n = 2 := two
  have cont := bell.smooth.continuous
  have eight : 0 < 8 * ε := by positivity
  obtain ⟨f, mem, ⟨C, C0, below⟩, big⟩ := exists_between e.le cont bell.compact bell.nonneg (half_pos eight)
  obtain ⟨⟨φ, B, B0, unit⟩, M, M0, order⟩ := And.intro (exists_unit e mem) h.strict.order
  simp only [Pi.smul_apply, smul_eq_mul] at order
  replace unit (p) := unit (pr p).det_fixed
  have A0 := A.nonneg
  have z (p) := (pr p).det.z_nonneg
  have z' (p) := (pr p).det.mirror.z_nonneg
  have zp (p m) : 0 ≤ (pr p).det.zp m := le_max_right ..
  have legs (p) (on : 0 < V p) : (pr p).det.z = 0 ↔ (pr p).det.mirror.z = 0 := by rw [(legs_det _).1, (legs_det _).2]; exact h.legs p on
  have both (p) (a : (pr p).det.z ≠ 0) (b : (pr p).det.mirror.z ≠ 0) : IsQuaternion (pr p).det :=
    (isQuaternion_det hi two ((legs_det (pr p)).1 ▸ (z p).lt_of_ne' a) ((legs_det (pr p)).2 ▸ (z' p).lt_of_ne' b)).1
  have rest (p) : 0 ≤ M * (pr p).det.mirror.z + (M + (A.M + 4)) * (pr p).det.z + (pr p).det.zp N + (pr p).det.zp A.d := by
    have := z p; have := z' p; have := zp p N; have := zp p A.d; positivity
  refine ⟨φ, fun ρ k => Scales.abs_mem_capped_of_rapid_decay e k fun K => let ⟨C, d⟩ := exists_rapid mem K; ⟨C, d.nonneg, fun p z => ⟨f, (unit (ρ p)).1.finite z, d.abs_le⟩⟩,
    ⟨B + C * (2 * M + A.M + 8), by positivity, fun p => ?_⟩, ?_, fun m m0 => ?_⟩
  · have one (m) := Finset.single_le_sum (s := {N, A.d}) (a := m) fun m _ => zp p m
    have a := one N (by simp); have b := one A.d (by simp)
    have v := le_max_left (V p) 0; have v0 := le_max_right (V p) 0
    have := z p; have := z' p; have := zp p N
    generalize hT : max (V p) 0 + _ = T
    have sum : (pr p).det.z + (pr p).det.mirror.z ≤ T := by linarith
    have T0 : 0 ≤ T := by linarith
    by_cases k : IsFinite (pr p).det ∨ IsQuaternion (pr p).det
    · have low := nonneg_of_order (((order p).mul C).add ((unit p).1.mul (-1))) (fun σ => show 0 ≤ C * ψ σ + -1 * f σ by linarith [below σ]) k
      rw [abs_of_nonneg C0, abs_neg, abs_one] at low
      linarith [mul_le_mul_of_nonneg_left sum B0, mul_le_mul_of_nonneg_left sum (mul_nonneg C0 M0), mul_le_mul_of_nonneg_left (show (pr p).det.z ≤ T by linarith) (mul_nonneg C0 A0),
        mul_le_mul_of_nonneg_left (show 8 * V p + 4 * (pr p).det.z + (pr p).det.zp N + (pr p).det.zp A.d ≤ 8 * T by linarith) C0]
    · grw [le_of_abs_le ((unit p).2 (by have := both p; tauto) (mt .inl k)), sum]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) T0
  · obtain ⟨⟨D, D0, theta⟩, F, F0, single⟩ := And.intro (exists_isOrder_theta e) (exists_single e.le mem eight big bell.compact)
    filter_upwards [eventually_ge_atTop (F * (B + D + M) * (1 + exp η))] with K large p p0 on le
    have q := both p p0.ne' (mt (legs p on).2 p0.ne')
    have sum := add_nonneg (z p) (z' p)
    have near : 8 * V p ≤ depth (pr p).det * ψ (spot (pr p).det) := by linarith [le_of_abs_le ((order p).pole q), zp p N, zp p A.d, mul_nonneg A0 (z p)]
    have ne : ψ (spot (pr p).det) ≠ 0 := fun e => by rw [e] at near; linarith
    have slow : (pr p).det.mirror.z ≤ exp η * (pr p).det.z := (div_le_iff₀ p0).1 <|
      ((le_mul_of_one_le_right (div_nonneg (z' p) (z p)) (le_add_of_nonneg_right (sq_nonneg _))).trans (le_exp_log _)).trans (exp_le_exp.2 (le_of_abs_le (bell.near ne)))
    have τ := (theta 0 _ q.1).pole q
    simp only [abs_zero, mul_zero, exp_zero, mul_one, sub_zero] at τ
    refine (single _ (subset_tsupport _ ne) (e := (B + D + M) * ((pr p).det.z + (pr p).det.mirror.z)) (depth_nonneg _) (τ.trans (by gcongr; linarith))
      (((unit p).1.pole q).trans (by gcongr; linarith)) (le_add_of_le_of_nonneg (by linarith) (by positivity))).trans ?_
    grw [slow, ← large]; linarith
  have finite := (FinitePlace.hasFiniteMulSupport (K := Fld (base n)) (Nat.cast_ne_zero.2 m0)).preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
  have each (v) (l : 0 < -log (FinitePlace.mk v (m : Fld (base n)))) :=
    (tendsto_id.atTop_mul_const l).eventually (eventually_node e mem cont bell.compact eight big v (mul_pos eight l))
  filter_upwards [finite.eventually_all.2 fun v _ => eventually_imp_distrib_left.2 (each v)] with K all p p0 on le
  have fast : (pr p).det.z = 0 := (z p).eq_or_lt'.resolve_right fun l => p0.ne' (zp_eq_zero_of_z_pos _ l m)
  have fin : IsFinite (pr p).det := ⟨fast, (legs p on).1 fast⟩
  have eq := (Horoball.primeOrder_eq_neg_mul_log (pr p).det_fixed fast m0).trans (mul_neg ..).symm
  have l := pos_of_mul_pos_right (eq ▸ p0) (zFin_nonneg ..)
  have slow := (mul_neg_log_finitePlace_le (pr p).det_fixed.isFixed_fieldMirror (by simpa using fin.2) m0 (pr p).det.prime).trans_eq (show _ = (pr p).det.mirror.zp m by simp)
  refine (all _ (fun e => l.ne' (neg_eq_zero.2 ((congrArg log e).trans log_one))) l (pr p).det_fixed fin (pos_of_mul_pos_left (eq ▸ p0) l.le) ((unit p).1.finite fin) ?_).trans_eq
    (by rw [eq, id]; ring)
  rw [show band _ ψ = _ from ((order p).finite fin).tsum_eq]
  rw [eq] at le
  linarith [rest p, mul_le_mul_of_nonneg_left slow pos.le]

theorem exists_global {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) {N o r η} {V : P → ℝ} {pr : P → Pair n} {A : Exact.TubeFamily N pr r} (h : A.IsBand o ψ V)
    (bell : Near.IsBell η ψ) (pos : 0 < ε) : ∃ φ : Exponent (base n), IsGlobal (pr · |>.det) V {N, A.d} ε fun p => (pr p).det.val φ :=
  (exists_capped hi two h bell pos).imp fun _ => And.right

end FormsAsCovers.Summit.Far.Boxes.Radial
