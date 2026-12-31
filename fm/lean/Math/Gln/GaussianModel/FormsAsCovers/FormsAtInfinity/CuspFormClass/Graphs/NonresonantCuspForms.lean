import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.PointClasses

namespace FormsAsCovers.Infinity.True.Single

open Newton Thom Filter Topology
open FormsAsCovers.Infinity.Norm (Setup Jet)
open Capelli (leafForms)
open Polar (Labels large)
open Exact (Ready Partition Tiny)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Infinity.Norm (Same Size)

variable {P : Type} {Y : Tests.Space P} {m n N : ℕ} {F : Setup Y} {y₀ δ : ℝ} {V : P → ℝ}

variable {A : Norm.Atlas (m + 2) F.toFibre}

def Central (A : Norm.Atlas n F.toFibre) (V : P → ℝ) : Prop := ∀ x ∈ A.points V, ‖detAt x‖ ≤ 3 ∧ ‖detAt x‖⁻¹ ≤ 3 ∧ ‖yAt x‖ ≤ 1

theorem central_of_slender {A : Norm.Atlas n F.toFibre} {τ W S η} (h : IsSlender A.At F.z τ V W y₀ η) (fit : Fit A y₀) (one : y₀ ≤ 1) (sub : ∀ p, 0 < S p → 0 < V p) :
    Central A S := fun x mem => by
  obtain ⟨⟨C, wide⟩, U, conv, on⟩ := And.intro h.wide (exists_converges mem)
  have det := norm_pos_iff.2 (A.ne mem.1).2.2
  have : |Real.log ‖detAt x‖| ≤ 1 := mem_of_converges conv mem.1 (Polar.continuous_det.norm.continuousAt.log det.ne').abs isClosed_Iic <|
    on.mono fun p on y m a => (wide p y a (A.ne m).2.2 (fit.small m) ((sub p on).trans_le (h.le p))).1
  have le {r} (p : 0 < r) (l : |Real.log r| ≤ 1) := ((Real.log_le_iff_le_exp p).1 (le_of_abs_le l)).trans Real.exp_one_lt_three.le
  exact ⟨le det this, le (inv_pos.2 det) (by simpa), (fit.small mem.1).le.trans one⟩

structure IsPart (A : Norm.Atlas (m + 2) F.toFibre) (V : P → ℝ) (ω Δ : Point (m + 2) → Jet (m + 2)) (b : ℂ) : Prop where
  closed : ∀ x ∈ A.Ω, (Δ x).2 = -(ω x).2
  green (β : ContDiffBump b) : Central A V → Steady A V β → Approaches A V (m + 1) fun x => (β (detAt x) : ℂ) • Δ x
  bounded : ∃ B, ∀ {t x}, Beside A t x → ∃ y, Same A.Γ x y ∧ Size (A.short y) (2 * (m + 1)) (Δ y).1 B
  short : ∀ ε > 0, ∀ᶠ δ in 𝓝 0, ∀ {t x}, Beside A t x → t ≤ δ → ‖detAt x - b‖ ≤ δ → ∃ y, Same A.Γ x y ∧ Size (A.short y) (2 * (m + 1)) (Δ y).1 ε
  continuous : ContinuousOn (fun x => (Δ x).1) (dom (m + 2))
  decay : ∀ ε > 0, ∃ R, ∀ {t x}, Beside A t x → ∃ y, Same A.Γ x y ∧ (Modest R y ∨ Size (A.short y) (2 * (m + 1)) (Δ y).1 ε)

theorem exists_joined {ω r} {Δ : ℂ → _} {s : Finset ℂ} (h : ∀ b ∈ s, IsPart A V ω (Δ b) b) (central : Central A V) (pr : 0 < r)
    (apart : ∀ b ∈ s, ∀ c ∈ s, ‖b - c‖ ≤ 4 * r → b = c)
    (near : ∀ x ∈ A.points V, ∃ b ∈ s, ‖detAt x - b‖ ≤ r) : ∃ θ, IsSingle A V ω θ s ∧ ∀ x, ∀ b ∈ s, ‖detAt x - b‖ ≤ r → θ x = Δ b x := by
  let β (b : ℂ) : ContDiffBump b := ⟨2 * r, 3 * r, by positivity, by linarith⟩
  have same {z b c} (i : b ∈ s) (j : c ∈ s) (l : ‖z - b‖ ≤ r) (k : ‖z - c‖ ≤ 3 * r) : c = b :=
    apart c j b i (by linarith [norm_sub_le_norm_sub_add_norm_sub c z b, norm_sub_rev c z])
  have const {z b c} (i : b ∈ s) (j : c ∈ s) (l : ‖z - b‖ ≤ r) : ∀ᶠ w in 𝓝 z, β c w = if c = b then 1 else 0 := by
    split_ifs with e
    · exact (β c).eventuallyEq_one_of_mem_ball (mem_ball_iff_norm.2 (show _ < 2 * r by rw [e]; linarith))
    exact ((continuous_id.sub continuous_const).norm.continuousAt.eventually_const_le (not_le.1 (mt (same i j l) e))).mono fun _ l =>
      (β c).zero_of_le_dist (l.trans (dist_eq_norm ..).ge)
  have eq {x b} (i : b ∈ s) (l : ‖detAt x - b‖ ≤ r) : (∑ c ∈ s, fun x => (β c (detAt x) : ℂ) • Δ c x) x = Δ b x := by
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem b i fun c j ne => by simp [(const i j l).self_of_nhds, ne]]; simp [(const i i l).self_of_nhds]
  refine ⟨∑ c ∈ s, fun x => (β c (detAt x) : ℂ) • Δ c x, ?_, fun _ _ => eq⟩
  refine ⟨fun x mem => ?_, Finset.sum_induction _ (Approaches A V (m + 1)) (fun _ _ => .add)
    (fun ε p => ⟨[], nofun, fun x _ => ⟨0, .zero nofun, Norm.Atlas.jetLE_zero.congr (by simp) p.le⟩⟩) fun c j => (h c j).green _ central fun x mem => ?_, ?_, fun ε p => ?_⟩
  · obtain ⟨b, i, l⟩ := near x mem
    rw [eq i l, (h b i).closed x mem.1]
  · obtain ⟨b, i, l⟩ := near x mem
    exact (const i j l).self_of_nhds ▸ const i j l
  · choose! B le using fun b i => (h b i).bounded
    obtain ⟨C, big⟩ := (s.eventually_all.2 fun b _ => eventually_ge_atTop (B b)).exists
    exact ⟨C, fun mem beside => let ⟨b, i, l⟩ := near _ mem
      (le b i beside).imp fun y k => ⟨k.1, by rw [eq i (k.1.base.1 ▸ l)]; exact k.2.of_le (big b i)⟩⟩
  filter_upwards [s.eventually_all.2 fun b i => (h b i).short ε p, eventually_le_nhds pr] with δ short small t x _ beside deep ⟨b, i, l⟩
  exact (short b i beside deep l).imp fun y k => ⟨k.1, by rw [eq i (k.1.base.1 ▸ l.trans small)]; exact k.2⟩

def Expands (A : Norm.Atlas (m + 2) F.toFibre) (ω : Point (m + 2) → Jet (m + 2)) (Δ : ℂ → Point (m + 2) → Jet (m + 2)) : Prop :=
  ∀ᶠ C in atTop, ∀ {t x}, Beside A t x → ∃ y, Same A.Γ x y ∧ HasTaylor (A.short y) y (ω y) (fun h => (Δ (detAt y * h.exp) y).1) C

variable [Divisors P] {L : Labels (m + 2) P}

def IsReady (A : Norm.Atlas (m + 2) F.toFibre) (N : ℕ) : Prop := ∃ (L : Labels (m + 2) P) (κ : _) (δ : ℝ) (h : _) (ψ : _) (C Q S : ℕ) (p : Partition (n := m + 2) N δ h ψ C Q),
  0 < δ ∧ Tiny (m + 2) N δ ∧ ∀ i : ℕ, Ready A F.z L N κ δ (p.sized i).frame ((i + 2) ^ S)

theorem continuousOn_series {U : ℕ → Forms n} {w : Point n → _} {θ} (hθ : θ ∈ Set.Ioo 0 1)
    (sum : ∀ x ∈ dom n, Tendsto (fun j => ∑ i ∈ .range j, U i x) atTop (𝓝 (w x))) (le : ∀ K ⊆ dom n, IsCompact K → ∃ C : ℝ, ∀ j, ∀ x ∈ K, ‖U j x‖ ≤ C * θ ^ j) :
    ContinuousOn w (dom n) := fun x m => by
  obtain ⟨K, near, sub, compact⟩ := local_compact_nhds (isOpen_dom.mem_nhds m)
  obtain ⟨C, le⟩ := le K sub compact
  have s := (summable_geometric_of_lt_one hθ.1.le hθ.2).mul_left C
  exact (((continuousOn_tsum (fun j x m => ((U j).smooth x (sub m)).continuousAt.continuousWithinAt) s le).congr fun x m =>
    tendsto_nhds_unique (sum x (sub m)) (s.of_norm_bounded (le · x m)).hasSum.tendsto_sum_nat).continuousAt near).continuousWithinAt

theorem enough_local (n) : ∀ᶠ S in enough n, ∀ {d ht} {U : ℕ → Forms n}, IsModerate d ht → (∀ B ∈ S, B ∈ under (fun _ => ht) U) →
    ∀ K ⊆ dom n, IsCompact K → ∃ C, ∀ j, ∀ x ∈ K, ‖U j x‖ ≤ C := by
  filter_upwards [enough_coeffs (one_mem (ops n)) 0] with S coeffs d ht U ⟨pos, E, mod⟩ bdd K sub compact
  have bound {f : Point n → ℝ} (c : ∀ x ∈ dom n, ContinuousAt f x) : ∀ᶠ C in atTop, ∀ x ∈ K, f x ≤ C :=
    let ⟨C, l⟩ := compact.bddAbove_image (f := f) fun x m => (c x (sub m)).continuousWithinAt
    (eventually_ge_atTop C).mono fun _ g x m => (l ⟨x, m, rfl⟩).trans g
  have det := Polar.continuous_det (n := n)
  obtain ⟨Q, one, frame, small, height⟩ := ((eventually_ge_atTop 1).and ((eventually_all.2 fun a => bound (f := fun x => ∑ b, ‖coframe b a x‖) fun x m =>
    tendsto_finsetSum _ fun b _ => ((coframe b a).smooth x m).continuousAt.norm).and ((bound (f := size) fun x m => by
      have y := (yC.smooth x m).continuousAt; have := norm_ne_zero_iff.2 m.1; have := norm_ne_zero_iff.2 m.2
      rw [funext yC_apply_eq_yAt] at y; unfold size; fun_prop (disch := assumption)).and
    (bound (f := fun x => E * (1 + ‖x.1‖ + ‖detAt x‖⁻¹) ^ d * ht (Matrix.of.symm 1)) fun x m => by have := norm_ne_zero_iff.2 m.2; fun_prop (disch := assumption))))).exists
  obtain ⟨C, pC, le⟩ := ((eventually_ge_atTop 0).and (coeffs (fun _ => pos) bdd Q)).exists
  refine ⟨Q ^ (4 * n) * (C * Q), fun j x m => (pi_norm_le_iff_of_nonempty _).2 fun s => ?_⟩
  have l : s.card ≤ 4 * n := s.card_le_univ.trans (by simp; omega)
  have : ht x.1 ≤ Q := (congrArg ht (Matrix.mul_one (.of x.1))).ge.trans ((mod x.1 (sub m).2 _ (Matrix.det_one.trans_ne one_ne_zero)).trans (height x m))
  refine (coeff_le (sub m) (frame · x m) s ((le j x (sub m) (small x m)).1 ⟨_, Nat.lt_succ_of_le l⟩)).trans ?_
  grw [pow_zero, div_one, this, pow_le_pow_right₀ one l]

theorem eventually_round (fit : Fit A y₀) (u : IsUniform A) (ready : IsReady A N) (group : A.Γ = Polar.congruence _ N) : ∀ᶠ a in atTop, ∀ᶠ S in enough (m + 2),
    ∀ {d ht f V} {b : ℂ} {U : ℕ → Forms (m + 2)} (β : ContDiffBump b), IsModerate d ht → (∀ g, 0 < ht g) → Reduces A.Γ ht a → (∀ γ ∈ A.Γ, Fixes γ f) → (∀ B ∈ S, B ∈ under (fun _ => ht) U) →
      (∀ j, U j ∈ leafForms _ (2 * (m + 1))) → (∀ j γ, Fixes γ f → right γ (U j) = U j) → (∀ j, U j ∈ round _) → Inside A y₀ V → Steady A V β →
      Approaches A V (m + 1) fun x => (β (detAt x) : ℂ) • ∑' j, jetOf x ((scale j : ℂ) • U j) := by
  obtain ⟨L, κ, δ, h, ψ, C, Q, _, part, pδ, tiny, ready⟩ := ready
  obtain ⟨a₀, green⟩ := approaches_harmonic fit u group tiny pδ part ready
  filter_upwards [eventually_ge_atTop a₀, series_limit fit.crude (m + 1)] with a big limit
  obtain ⟨S, ⟨limit, sum, falls⟩, fin, s⟩ := enough_finite (limit.and ((enough_summable _).and (Exact.enough_falls m)))
  filter_upwards [fin.eventually_all.2 fun B b => (enough_mem (s b)).and (enough_primitive (s b))] with R q d ht f V b U β mod pos red fixes bdd leaf fixed even inside steady
  have red₀ : Reduces (Polar.congruence _ N) ht a₀ := group ▸ fun M => (red M).imp fun _ h x i s => (h x i s).imp fun γ => .imp_right fun ⟨R, r, g, inv, le⟩ =>
    ⟨R, r, g, inv, le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r big) (pos _).le) le⟩
  have hv B b := ((q B b).2 mod bdd).2
  have total B b := bdd B (q B b).1
  have rest B b := under_sub (total B b) (hv B b)
  replace limit := limit pos red inside fixes rest (fun j => by unfold Thom.harmonic; exact sub_mem (leaf j) ((berezinMean_projective _ _).leaf (etaPow_leaf _)))
    (fun j γ z => by simp only [map_sub, right_primitive, fixed j γ z]) fun j => dil_round (even j)
  have ⟨M, _, _, _, le⟩ := inside
  obtain ⟨T, one, big⟩ := exists_ge_ge 1 M
  let χ : ContDiffBump (0 : ℂ) := ⟨2 * T, 3 * T, by linarith, by linarith⟩
  let θ : ContDiffBump (0 : ℂ) := ⟨(3 * T)⁻¹, T⁻¹, by positivity, by gcongr; linarith⟩
  replace falls := falls mod (fun B b => bdd B (q B b).1) red₀ (fun j γ m => fixed j γ (fixes γ (group ▸ m))) (β := fun z => β z * (χ z * (1 - θ z)))
    (β.contDiff.mul (χ.contDiff.mul (contDiff_const.sub θ.contDiff))) (3 * T) (by linarith) fun _ m =>
      closure_minimal (t := norm ⁻¹' Set.Icc (3 * T)⁻¹ (3 * T)) (s := Function.support fun z => χ z * (1 - θ z))
        (fun z ne => ⟨not_lt.1 fun l => ne (by simp [θ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 l.le)]),
          not_lt.1 fun l => ne (by simp [χ.zero_of_le_dist (x := z) (by simpa using l.le)])⟩) (isClosed_Icc.preimage continuous_norm) (tsupport_mul_subset_right m)
  obtain ⟨⟨K, k, re⟩, K', k', im⟩ := And.intro (falls Complex.reCLM) (falls Complex.imCLM)
  have whole (x) (m : x ∈ A.points V) : ∀ᶠ z in 𝓝 (detAt x), χ z * (1 - θ z) = 1 := by
    have p := norm_pos_iff.2 (A.ne m.1).2.2
    have := inv_pos.2 p; have := norm_nonneg (yAt x); have := (le x m).2
    filter_upwards [χ.eventuallyEq_one_of_mem_ball (x := detAt x) (mem_ball_zero_iff.2 (show _ < 2 * T by linarith)),
      (continuous_norm.tendsto (detAt x)).eventually_const_le (u := T⁻¹) (inv_lt_of_inv_lt₀ p (by linarith))] with z a b
    simp [a, θ.zero_of_le_dist (x := z) (by simpa)]
  refine ((green (β := fun z => β z * (χ z * (1 - θ z))) inside (fun x m => ((steady x m).and (whole x m)).mono fun z e => by simp only [e, (whole x m).self_of_nhds])
    (add_pos k k') (fun j => (re j).mono (by linarith)) (fun j => (im j).mono (by linarith)) _ fun x i => (sum mod.nonneg hv x i).hasSum).add
    (approaches_of_limit (limit_cut limit β.contDiff (fun _ => (abs_of_nonneg β.nonneg).trans_le β.le_one) steady))).congr fun x mem => ?_
  have i : x ∈ dom _ := ⟨(A.ne mem.1).1, (A.ne mem.1).2.2⟩
  simp only [Pi.add_apply, (whole x mem).self_of_nhds, mul_one, ← (sum mod.nonneg hv x i).tsum_add (sum mod.nonneg rest x i), ← map_add, ← smul_add, add_sub_cancel]

set_option maxHeartbeats 800000 in
theorem exists_parts (fit : Fit A y₀) (py : 0 < y₀) (u : IsUniform A) (ready : IsReady A N) (group : A.Γ = Polar.congruence _ N) {μ f}
    (cusp : Exact.Cuspidal N μ f) (free : ∀ e k, Capelli.NonResonant (μ e) k) :
    ∃ ω Δ, (∃ e, IsShape y₀ A f ω e) ∧ Expands A ω Δ ∧ ∀ {V}, Inside A y₀ V → ∀ b ≠ 0, IsPart A V ω (Δ b) b := by
  obtain ⟨k₀, even⟩ := u.modest
  obtain ⟨e, power⟩ := Polar.pol fun R => ((1 + (m + 2 : ℕ) * R + R ^ k₀) ^ (2 * (m + 1))) ^ 2
  obtain ⟨a, larger, shape, green, short⟩ := ((eventually_ge_atTop e).and ((fit.eventually_shape py).and ((eventually_round fit u ready group).and
    (enough_short (d := 2 * m + 1) fit u (by omega))))).exists
  obtain ⟨d, ht, mod, pos, bdd, red⟩ := cusp.decays a
  obtain ⟨S, ⟨⟨green, short⟩, sum, near⟩, fin, s⟩ := enough_finite ((green.and short).and ((enough_summable _).and (enough_local _)))
  obtain ⟨R, k, q, family⟩ := exists_family (by omega) d a (fin.eventually_all.2 fun B b => (enough_mem (s b)).and (enough_primitive (s b)))
  obtain ⟨T, one, ω, U, diagonal, shift, C, pC, taylor⟩ := family mod pos cusp.character bdd (free · k)
  rw [← group] at red
  have has {b} ne x i := (sum mod.nonneg (fun B o => (shift b ne).bdd B (q B o).1) x i).hasSum
  refine ⟨_, fun b x => (2⁻¹ : ℂ) ^ (m + 1) • ∑' j, jetOf x ((scale j : ℂ) • U b j), shape mod pos bdd red (group ▸ cusp.fixes) one diagonal, ?_, fun {V} inside b ne => ?_⟩
  all_goals generalize (2⁻¹ : ℂ) ^ (m + 1) = c
  · obtain ⟨D, -, label⟩ := exists_modest fit red
    refine (eventually_ge_atTop (‖c‖ * C * D)).mono fun B large t x beside => ?_
    obtain ⟨y, R, same, modest, le⟩ := label beside
    replace beside := beside.same fit same
    have := modest.two; have := pos y.1; have := one_le_bulk y
    obtain ⟨p₁, p₂⟩ : 0 ≤ (m + 2 : ℕ) * R ∧ 0 ≤ R ^ k₀ := ⟨by positivity, by positivity⟩
    refine ⟨y, same, (taylor (Q := 1 + (m + 2 : ℕ) * R + R ^ k₀) ⟨modest.mem, by linarith, fun i => ?_,
      (even beside.mem modest).imp fun _ => .imp_right fun s i => (s i).of_le (by linarith)⟩ (beside.size_le modest.unit)
      ⟨inv_le_of_inv_le₀ (norm_pos_iff.2 modest.det) beside.det_le.2, beside.det_le.1⟩
      fun h => (has (mul_ne_zero modest.det h.exp_ne_zero) y modest.mem).map (AddMonoidHom.fst _ _) continuous_fst).smul c ?_⟩
    · obtain j | j := i
      · exact le_trans (b := 1) (by simp [coframe, Capelli.single_apply, apply_ite norm]) (by linarith)
      exact le_trans (b := (m + 2 : ℕ) * R) (by simpa [coframe] using Finset.sum_le_sum (s := .univ) fun i _ => modest.inv j i) (by linarith)
    grw [← large, ← le, ← (power R modest.two).trans (pow_le_pow_right₀ (by linarith) larger), Nat.add_one_sub_one]; apply le_of_eq; ring
  obtain ⟨U, w, e⟩ : ∃ X, IsShift R ht f b (c • ω) X ∧ ∀ x, c • ∑' j, jetOf x ((scale j : ℂ) • U b j) = ∑' j, jetOf x ((scale j : ℂ) • X j) := have w := shift b ne
    ⟨(c • U b ·), ⟨fun j => Submodule.smul_mem _ _ (w.leaf j), fun j γ z => by rw [map_smul, w.fixed j γ z], fun B o M => (Submodule.smul_mem _ c (w.bdd B o) M).imp (by simp),
      fun j x e => by simp [w.zero j x e], fun j => Submodule.smul_mem _ _ (w.round j),
      fun x i => by simpa only [smul_comm _ c, (jetOf x).map_smul c, ← Finset.smul_sum, smul_neg] using! (w.closed x i).const_smul c⟩,
      fun x => by simp only [smul_comm _ c, (jetOf x).map_smul c, tsum_const_smul'']⟩
  simp only [e]
  have total B b := w.bdd B (q B b).1
  have has x i := (sum mod.nonneg total x i).hasSum
  obtain ⟨bounded, decay, short⟩ := short (b := b) (Δ := fun x => (∑' j, jetOf x ((scale j : ℂ) • U j)).1) red pos total (fun j => (isDifferentialOfDegree_partOp 0).hor (w.leaf j))
    (fun j => mem_of_zero ne (w.zero j)) fun x i => (has x i).map (AddMonoidHom.fst _ _) continuous_fst
  refine ⟨fun x mem => ?_, fun β _ => green β mod pos red (group ▸ cusp.fixes) total w.leaf w.fixed w.round inside, bounded, short,
    continuousOn_series (U := fun j => (scale j : ℂ) • U j) (θ := 2⁻¹) (by norm_num)
      (fun x i => ((has x i).map (AddMonoidHom.fst _ _) continuous_fst).tendsto_sum_nat) fun K s c => (near mod total K s c).imp fun C l j x m => ?_, decay⟩
  · have i : x ∈ dom _ := ⟨(A.ne mem).1, (A.ne mem).2.2⟩
    exact tendsto_nhds_unique ((has x i).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).snd_nhds (w.closed x i)
  grw [Forms.smul_apply, norm_smul, l j x m]; simp [scale, mul_comm]

variable (L) in
theorem eventually_isReady : ∀ᶠ y₀ in 𝓝[>] 0, ∃ M ≠ 0, ∀ N ≥ 3, M ∣ N → ∀ κ, ∀ᶠ H in large P, ∀ {Y : Tests.Space P} (F : Setup Y), (∀ u, u ∈ Y.Convex ↔ IsConvex u) →
    F.z = L.z → F.H = H → ∀ {A : Norm.Atlas (m + 2) F.toFibre}, L.IsAtlas A N κ y₀ → IsReady A N := by
  obtain ⟨y₁, p₁, lifts⟩ := L.eventually_lifts
  obtain ⟨y₂, p₂, flat⟩ := L.eventually_flat
  filter_upwards [Ioc_mem_nhdsGT p₁, Ioc_mem_nhdsGT p₂] with y₀ l₁ l₂
  obtain ⟨M, ne, _, -, δ, pδ, ready⟩ := Exact.exists_ready L l₁.1
  refine ⟨M, ne, fun N three dvd κ => ?_⟩
  obtain ⟨tiny, ready⟩ := ready N three dvd
  obtain ⟨h, ψ, C, Q, part⟩ := Exact.exists_partition tiny pδ
  obtain ⟨S, ready⟩ := ready κ h part.sized
  filter_upwards [lifts, flat, ready] with H lifts flat ready Y F hY ez eH A atlas
  refine ⟨L, κ, δ, h, ψ, C, Q, S, part, pδ, tiny, fun i =>
    { ready (D := 0) hY ez eH atlas ⟨zero_mem _, le_rfl, F.nonneg, 0, zero_mem _, by simp⟩ (by simp [Norm.Atlas.points]) i with
      concave := F.concave_z, lifts x m := ?_ }⟩
  obtain ⟨p, α, det, small⟩ : x ∈ Polar.domain _ y₀ := atlas.domain ▸ m.1
  exact ⟨lifts F.toFibre hY ez eH x p det (small.le.trans l₁.2), eH ▸ flat x p α det (small.le.trans l₂.2)⟩

end FormsAsCovers.Infinity.True.Single
