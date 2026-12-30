import Gln.GaussianModel.AllRanks.Ample.Average
noncomputable section
namespace Grand.Ample.Inner
open Limit Entry Real
open scoped SchwartzMap
variable {n C : ℕ} {ι P : Type} [Places n P] {R ε η m ℓ : ι → ℝ} {N : ι → Window} {ψ : 𝓢(Euc (Fin n), ℝ)}

theorem Extrapolates.mono {M M' ε ε' : ℝ} (h : Extrapolates n M ε) (l : M ≤ M') (k : M * ε ≤ M' * ε') : Extrapolates n M' ε' :=
  let ⟨m, a, s, c₀, h1, h2, h3, h4, h5⟩ := h
  ⟨m, a, s, c₀, h1.trans l, h2.trans l, h3, fun j => ⟨(h4 j).1.trans l, (h4 j).2.1, (h4 j).2.2.trans l⟩, fun c w τ p s => (h5 c w τ p s).trans (by nlinarith [c.z_nonneg])⟩

variable (n) in
theorem extrapolates (K : ℕ) : ∃ M ≥ (1 : ℝ), ∀ R ≥ (1 : ℝ), Extrapolates n (M * R) (R ^ K)⁻¹ := by
  obtain ⟨m, a, s, c₀, C, one, s1, H⟩ := richardson_extrapolation_single_atom n K
  have e := Filter.eventually_ge_atTop (α := ℝ)
  obtain ⟨M, M1, hm, hc, hC, h⟩ := ((e 1).and ((e m).and ((e |c₀|).and ((e C).and (Filter.eventually_all.2 fun k => (e |a k|).and (e (s k))))))).exists
  refine ⟨M, M1, fun R l => ⟨m, a, (s · * R), c₀, by nlinarith, by nlinarith, one, fun k => by refine ⟨?_, ?_, ?_⟩ <;> nlinarith [h k, s1 k], fun c w τ p k => ?_⟩⟩
  have := c.z_nonneg
  have := spread_nonneg c τ
  simp only [mul_assoc]
  grw [H c (R * w) τ (by positivity), hC, k, div_mul_cancel_right₀ p.ne', pow_succ, inv_pow, show R⁻¹ ≤ R from (inv_le_one_of_one_le₀ l).trans l]; linarith

variable (n) in
structure Tolerance (R ε : ι → ℝ) : Prop where
  pos (i) : 0 < ε i
  le (i) : ε i ≤ 1
  log : Bounded R fun i => log (ε i)
  ext : ∃ M, Bounded R M ∧ (∀ i, 1 ≤ M i) ∧ ∀ i, Extrapolates n (M i) (ε i)

variable (n) in
theorem exists_tolerance (h : Bounded R η) (p : ∀ i, 0 ≤ η i) :
    ∃ ε ε₀ b : ι → ℝ, Tolerance n R ε ∧ Negligible R ε₀ ∧ Bounded R b ∧ ∀ i, ε i ≤ η i + ε₀ i ∧ η i ≤ b i * ε i := by
  obtain ⟨M, M1, H⟩ := extrapolates n 0
  have B (i) := one_le_big (R i)
  obtain ⟨δ, hδ, δ0, E⟩ := exists_negligible (R := R) (Q := fun i => Extrapolates n (M * big (R i) ^ 2)) (fun _ _ _ l h => h.mono le_rfl (by gcongr)) fun K => by
    obtain ⟨L, L1, G⟩ := extrapolates n K
    refine ⟨L ^ K, fun i => ?_⟩
    have := B i
    rcases le_total L (big (R i)) with l | l
    · have k : L * big (R i) ≤ M * big (R i) ^ 2 := by grw [l, ← M1.le]; linarith
      exact (G _ this).mono k (by grw [k, ← L1.le]; simp)
    · have k : M * 1 ≤ M * big (R i) ^ 2 := by grw [← this]; simp
      exact (H 1 le_rfl).mono k (mul_le_mul k (by rw [← div_pow]; simpa using one_le_pow₀ ((one_le_div (big_pos _)).2 l)) (by simp) (by positivity))
  have hε := hδ.add (negligible_exp_neg (R := R) (T := fun i => big (R i)) (Bounded.self.of_abs_le fun i => abs_le_big _) (fun _ => (big_pos _).le) one_pos)
  have low (i) : exp (-(1 * big (R i))) ≤ min 1 (η i + (δ i + exp (-(1 * big (R i))))) := le_min (exp_le_one_iff.2 (by linarith [B i])) (by linarith [p i, δ0 i])
  have pos (i) := (exp_pos _).trans_le (low i)
  obtain ⟨b, hb, b1, k⟩ := ((AuxOrderCondition.le h).and (.le hδ.bounded)).out
  have K {i x} (u : x ≤ b i) (v : x ≤ η i + δ i) : x ≤ b i * min 1 (η i + (δ i + exp (-(1 * big (R i))))) := by
    rw [mul_min_of_nonneg _ _ (by linarith [b1 i])]; exact le_min (by linarith) (by nlinarith [p i, δ0 i, b1 i, exp_pos (-(1 * big (R i)))])
  refine ⟨_, _, b, ⟨pos, fun _ => min_le_left .., Bounded.self.big.of_abs_le fun i => ?_, fun i => M * big (R i) ^ 2 * b i,
    ((Bounded.const M).mul (Bounded.self.big.pow 2)).mul hb, fun i => by beta_reduce; grw [← b1 i, ← B i]; simpa, fun i => (E i).mono (le_mul_of_one_le_right (by positivity) (b1 i)) ?_⟩,
    hε, hb, fun i => ⟨min_le_right .., K (k i).1 (by linarith [δ0 i])⟩⟩
  · rw [abs_of_nonpos (log_nonpos (pos i).le (min_le_left ..))]; linarith [(le_log_iff_exp_le (pos i)).2 (low i)]
  · rw [mul_assoc _ (b i)]; gcongr; exact K (k i).2 (by linarith [p i])

theorem ord_z : Ord R (fun _ => majorant) fun _ (p : P) => z p :=
  let ⟨M, h⟩ := (isConvex_z (P := P)).exists_size; .of_le (fun _ => h_nonneg) (.const M) fun _ => h

@[reducible] def Tolerance.thinStandardScales (T : Tolerance n R ε) {g : ι → P → ℝ} (g0 : ∀ i p, 0 ≤ g i p) (hg : Ord R (fun _ => majorant) g) (y Ψ : ι → P → ℝ) : Regime ι P where
  R := R
  ε := ε
  ε_pos := T.pos
  ε_le := T.le
  e i p := z p + g i p + ε i * majorant p
  le_e i p := le_add_of_nonneg_left (add_nonneg (chain p).z_nonneg (g0 i p))
  e_le := (ord_z.add hg).add ((Ord.refl fun _ => h_nonneg).smul ((Bounded.const 1).of_nonneg (fun i => (T.pos i).le) T.le))
  Std i M D := ∃ a b, |a| ≤ M ∧ |b| ≤ M ∧ ∀ p, |D p - a * y i p - b * Ψ i p| ≤ M * (z p + g i p + ε i * majorant p)
  std_add := fun ⟨a, b, u, v, h⟩ ⟨a', b', u', v', h'⟩ => ⟨a + a', b + b', by grw [abs_add_le, u, u'], by grw [abs_add_le, v, v'], fun p =>
    abs_le.2 ⟨by linarith [abs_le.1 (h p), abs_le.1 (h' p)], by linarith [abs_le.1 (h p), abs_le.1 (h' p)]⟩⟩
  std_smul {_ c _ _} l := fun ⟨a, b, u, v, h⟩ => ⟨c * a, c * b, by grw [abs_mul, abs_of_nonneg l, u], by grw [abs_mul, abs_of_nonneg l, v], fun p => by
    simp only [mul_assoc, ← mul_sub]; grw [abs_mul, abs_of_nonneg l, h]⟩
  std_thin l h := ⟨0, 0, by simpa, by simpa, by simpa using h⟩

theorem Tolerance.fibre (T : Tolerance n R ε) {g : ι → P → ℝ} (g0 hg y Ψ) : (T.thinStandardScales (g := g) g0 hg y Ψ).Fibre z :=
  ⟨fun p => (chain p).z_nonneg, (Regime.Up.up_of_isConvex fun _ => isConvex_z).mem ((Ord.refl (Regime.e_nonneg _)).le fun i p =>
    (abs_of_nonneg (chain p).z_nonneg).trans_le (by dsimp only; linarith [g0 i p, mul_pos (T.pos i) (majorant_pos p)])), T.log⟩

structure Averages (R : ι → ℝ) (N : ι → Window) (ψ : 𝓢(Euc (Fin n), ℝ)) (m : ι → ℝ) (y Ψ : ι → P → ℝ) : Prop where
  ord : Ord R (fun _ => majorant) Ψ
  near : ∃ κ b η : ι → ℝ, Bounded R κ ∧ Bounded R b ∧ Negligible R η ∧ ∀ i, m i ≤ κ i ∧ 0 ≤ b i ∧ ∀ p, ∀ t ∈ (chain p).times (N i).mod, Moderate (m i) ((chain p).ball (N i) t) →
    |Ψ i p - ((chain p).before (N i).mod t (average ψ (κ i) (N i).den) - ψ 0 * t)| ≤ b i * (y i p - t + z p) + η i * majorant p

theorem exists_level (size : Bounded R fun i => ((N i).size : ℝ)) (N₀ : Window) (hm : Bounded R m) : ∃ N' : ι → Window, (Bounded R fun i => ((N' i).size : ℝ)) ∧
    ∀ i, Finer (N i) (N' i) ∧ N₀.mod ∣ (N' i).mod ∧ ∃ j, 6 ^ (j + 1) ∣ (N' i).size ∧ m i < 2 ^ (j + 1) := by
  choose j a b using fun i => exists_nat_pow_near (one_le_big (m i)) one_lt_two
  refine ⟨fun i => .of (N i).den ((N i).mod * (N₀.mod * 6 ^ (j i + 1))), (size.mul ((Bounded.const (N₀.mod : ℝ)).mul ((hm.big.pow 3).mul (.const 6)))).of_nonneg (fun _ => by positivity) fun i => ?_,
    fun i => ⟨⟨rfl, dvd_mul_right ..⟩, (dvd_mul_right ..).mul_left _, j i, ((dvd_mul_left ..).mul_left _).mul_left _, (le_big _).trans_lt (b i)⟩⟩
  dsimp only
  grw [← mul_assoc, (N i).den_mul_mod, ← a i, pow_right_comm, pow_succ]; push_cast; gcongr; norm_num

theorem exists_recorded (T : Tolerance n R ε) (E : ∀ p : P, Estimates (chain p) C (majorant p)) (size : Bounded R fun i => ((N i).size : ℝ)) (N₀ : Window)
    (ψ0 : ∀ u, 0 ≤ ψ u) (ψ1 : 0 < ψ 0) (hm : Bounded R m) (m1 : ∀ i, 1 ≤ m i) (hl : Bounded R ℓ) :
    ∃ (N' : ι → Window) (w : ι → ℝ) (y Ψ : ι → P → ℝ), (∀ i, Finer (N i) (N' i)) ∧ (∀ i, N₀.mod ∣ (N' i).mod) ∧ Cutoff R N' m (fun i => m i * exp (4 * C + 18)) w y ∧
      Averages R N' ψ m y Ψ ∧ ∀ g g0 hg, Recorded (T.thinStandardScales (g := g) g0 hg y Ψ) N' ℓ y := by
  obtain ⟨M, hM, M1, ext⟩ := T.ext
  obtain ⟨ρ, hρ, ρ1, ρl⟩ := (AuxOrderCondition.le ((Bounded.const 4).mul hl)).out
  have K1 (i) : 1 ≤ exp (4 * C + 18) * ρ i := one_le_mul_of_one_le_of_one_le (one_le_exp (by positivity)) (ρ1 i)
  obtain ⟨W, hW, W1, We⟩ : ∃ W : ι → ℝ, Bounded R W ∧ (∀ i, 1 ≤ W i) ∧ ∀ i, m i * (exp (4 * C + 18) * ρ i) = W i :=
    ⟨_, by fun_prop, fun i => one_le_mul_of_one_le_of_one_le (m1 i) (K1 i), fun _ => rfl⟩
  have MW (i) : W i ≤ M i * W i := by nlinarith [M1 i, W1 i]
  obtain ⟨δ, δ0, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((ψ.continuous.tendsto 0).eventually_const_le (half_lt_self ψ1))
  have hr : Bounded R fun i => 2 * (2 * ρ i + 6 * (M i * W i)) := by fun_prop
  obtain ⟨κ, hκ, κ1, κl⟩ := ((AuxOrderCondition.le hm).and ((AuxOrderCondition.le hr).and (.le (hr.div_const δ)))).out
  have κR (i) : κ i ≤ κ i * big (R i) := by nlinarith [κ1 i, one_le_big (R i)]
  obtain ⟨w, hw, w1, wl⟩ := (AuxOrderCondition.le (((Bounded.const 4).mul (hκ.mul Bounded.self.big)).add (.const 4))).out
  have Ww (i) : 12 * W i ≤ w i ∧ 2 * ρ i ≤ w i ∧ 2 * (2 * ρ i + 6 * (M i * W i)) ≤ w i := by refine ⟨?_, ?_, ?_⟩ <;> linarith [wl i, κR i, (κl i).2.1, MW i, W1 i, ρ1 i]
  obtain ⟨N', size, H⟩ := exists_level size N₀ (m := fun i => m i * (exp (4 * C + 18) * ρ i + 2 * w i)) (by fun_prop)
  choose fine base j dv high using H
  have six (i) := (dvd_pow_self 6 (j i).succ_ne_zero).trans (dv i)
  have A (i) (p : P) : Atoms (chain p) (N' i) := Classical.arbitrary _
  obtain ⟨y, up, Y⟩ := exists_stop A (T.fibre (fun _ _ => le_rfl) (.zero fun _ => h_nonneg) 0 0) E six hw W1 fun i => (Ww i).1
  let y₁ (i p) := y i p - (2 * C + 16) * z p
  let y₂ (i p) := y₁ i p - log (ρ i) * z p
  let φ (i) (u : Euc (Fin n)) := ψ ((κ i)⁻¹ • u) * disc (κ i * big (R i)) u
  let Ψ (i p) := ∑ a, φ i (spot (A i p) (w i) a) * horo A w y₁ i a p
  have hφ : SmoothAddr R φ := fun _ _ _ _ u _ _ a => ((Alg.Vec.of_equiv (v := fun i x => (κ i)⁻¹ • u i x) (WithLp.linearEquiv 2 ℝ _) fun k =>
    (a.addr k).smul (.inv_of_le one_pos κ1)).schwartz ψ).mul (smooth_disc (fun i => (κ1 i).trans (κR i)) a)
  have supp {i u} (k : φ i u ≠ 0) := le_of_disc ((κ1 i).trans (κR i)) (right_ne_zero_of_mul k)
  have stop (g g0 hg) : Stopped A (T.thinStandardScales (g := g) g0 hg y₂ Ψ) C W w y₁ := by
    have F := T.fibre g0 hg y₂ Ψ
    have L := F.mem.1.smul (hρ.log ρ1)
    refine ⟨F, E, size, hw, W1, fun i => (Ww i).1, (L.sub ((((up (T.thinStandardScales g0 hg y₂ Ψ) rfl rfl F).add (F.mem.1.smul (.const (2 * C + 16 : ℝ))).up).add L.up).of_std
      (.of_forall fun i M l => ⟨-1, 0, by simpa, by simp; linarith, fun p => ?_⟩))).congr fun _ _ => by ring, fun i p => by linarith [(Y i p).2]⟩
    exact (abs_eq_zero.2 (by ring)).trans_le (mul_nonneg (by linarith) ((T.thinStandardScales g0 hg y₂ Ψ).e_nonneg i p))
  have h := stop _ (fun _ _ => le_rfl) (.zero fun _ => h_nonneg)
  obtain ⟨v, hv, v1, V⟩ := (((AuxOrderCondition.le (.const 2)).and ((AuxOrderCondition.le hw).and (.le size))).and (.le ((Bounded.const 2).mul hw))).out
  choose V V' using V
  have z0 (p : P) := (chain p).z_nonneg
  have le (i p) : y₂ i p ≤ y₁ i p := sub_le_self _ (mul_nonneg (log_nonneg (ρ1 i)) (z0 p))
  have late {i p t} (u : t ∈ (chain p).times (N' i).mod) (k : Moderate (m i) ((chain p).ball (N' i) t)) : t ≤ y₂ i p := by
    have := le_cap_of_moderate (A i p) u k (by linarith [m1 i]) (K1 i) (We i).le (by linarith [Ww i, W1 i]) (dv i) (high i)
    rw [log_mul (exp_ne_zero _) (by linarith [ρ1 i]), log_exp] at this; linarith [(Y i p).1]
  obtain ⟨L, hL, L1, lip⟩ := (hφ.lipschitz_addr hw).out
  replace lip (i p a) := (lip i _ (norm_spot (A i p) (h.pos i).le a)).1
  have card := bounded_cells (n := n) size
  refine ⟨N', v, y₂, Ψ, fine, base, ⟨hv, fun i => (V i).1, fun i => (V i).2.2, ?_, fun l => mem_times_of_lt _ (h.pos _) (h.lt_stop (l.trans_le (le ..))),
    fun l => moderate_of_lt _ (w1 _) (h.lt_stop (l.trans_le (le ..))) (V _).2.1 (V _).2.2, fun {i p t} l => ?_, late⟩,
    ⟨.sum card fun a => ((h.horo_size a).mul_one (.one hL fun i p => lip i p (a i))).congr fun _ _ => mul_comm .., ?_⟩, fun g g0 hg => ?_⟩
  · have o := (Ord.refl fun _ => h_nonneg (X := P)).smul (hv.pow C)
    refine (((o.neg.sub (ord_z.smul (.const (2 * C + 2 : ℝ)))).between o fun i p => ⟨?_, ?_⟩).sub (ord_z.smul (.const _))).sub (ord_z.smul (hρ.log ρ1))
    · linarith [(Y i p).1, le_cap_stop (A i p) (E p) (W1 i) (w := 2 * w i) (by linarith [w1 i]) (V i).1 (V' i) (V i).2.2]
    · exact (Y i p).2.trans ((cap_le ..).trans (stop_le _ (E p) (w1 i) (V i).1 (V i).2.1 (V i).2.2))
  · have := m1 i
    have := ρ1 i
    by_cases e : z p = 0
    · rw [spread_of_sharp e]; positivity
    grw [spread_mono _ l.le, spread_eq _ _ (y₁ i p), h.spread_le' le_rfl, ← We, sub_sub_cancel_left, neg_div, mul_div_cancel_right₀ _ e, exp_neg, exp_log (by positivity)]
    apply le_of_eq; field_simp
  · obtain ⟨η, hη, tail⟩ := negligible_tail ψ hκ κ1 C
    obtain ⟨b, hb, b1, B⟩ := ((AuxOrderCondition.le (card.mul hL)).and (.le (((card.mul hL).mul (hρ.log ρ1)).add ((hv.pow C).mul (bounded_average ψ hκ κ1 (fun i => (N' i).den) C))))).out
    refine ⟨κ, b, _, hκ, hb, (hv.pow C).mul_negligible hη, fun i => ⟨(κl i).1, by linarith [b1 i], fun p t u k => ?_⟩⟩
    have κ0 := one_pos.trans_le (κ1 i)
    have l := sub_nonneg.2 ((late u k).trans (le i p))
    have e := (E p).before_sub_le (A i p) (F := fun x => φ i x.1) (ε := η i) (V i).1 (V i).2.2 u (moderate_mono k (by linarith [m1 i]) (by linarith [(κl i).1, κR i, wl i, V i]))
      (fits_average ψ κ0 _) fun x => by rw [average_point ψ κ0]; exact tail i x.1
    rw [average_zero ψ κ0 (NeZero.ne _), tsum_age _ (h.pos i) (by linarith [h.le_stop' i p, z0 p]) fun u k => by linarith [supp k, wl i]] at e
    have := L1 i
    have f := abs_sum_le (f := fun a => φ i (spot (A i p) (w i) a) * (horo A w y₁ i a p - (A i p).age t (first (A i p) (w i) a))) (a := L i * (y₁ i p - t)) le_rfl (by positivity) fun a => by
      grw [abs_mul, lip]; gcongr
      unfold horo Atoms.age; split_ifs
      exacts [by simpa using l, (abs_max_sub_max_le_abs ..).trans (by simp [abs_of_nonneg l])]
    simp only [mul_sub, Finset.sum_sub_distrib] at f
    have := mul_le_mul_of_nonneg_right (B i).1 (sub_nonneg.2 (late u k))
    have := mul_le_mul_of_nonneg_right (B i).2 (z0 p)
    rw [abs_le] at e f ⊢; constructor <;> linarith
  replace h := stop g g0 hg
  refine h.recorded ρ1 (fun i => (Ww i).2.1) (fun i => by nlinarith [ρl i, ρ1 i]) fun a ω hω s => ?_
  have ne (i) : ∃ b : (N' i).Cell n, b ≠ 0 ∧ (a i ≠ 0 → b = a i) := by
    have : NeZero n := ⟨(chain (Divisors.nonempty P).some).dim_ne_zero⟩
    have : Fact (1 < (N' i).size) := ⟨lt_of_lt_of_le (by simp) (Nat.le_of_dvd (NeZero.pos _) (six i))⟩
    exact (em (a i = 0)).elim (fun e => ⟨1, one_ne_zero, absurd e⟩) fun e => ⟨_, e, fun _ => rfl⟩
  choose b ne e using ne
  refine ((h.exact hM M1 ext (ρ := fun i => 2 * ρ i) (fun i => by linarith [ρ1 i]) (fun i => (Ww i).2.2) ne (h.rough (ρ := fun i => 2 * (κ i * big (R i))) (ψ := fun i u => 2 / ψ 0 * φ i u)
    (fun i => by linarith [ρ1 i, MW i, W1 i]) (fun i => by linarith [(κl i).2.1, κR i, κ1 i]) (fun i => by linarith [wl i]) (fun _ _ _ _ _ _ _ a => (hφ a).smul (.const _))
    (fun _ _ => mul_nonneg (by positivity) (mul_nonneg (ψ0 _) (hat_nonneg _))) (fun _ _ k => supp (right_ne_zero_of_mul k)) (fun i u l => ?_)
    (.of_bounded (.const |2 / ψ 0|) fun i M _ l => ⟨0, _, by simp; linarith, l, fun p => ?_⟩) b) hω s).smul
    (b := fun i => if a i = 0 then 0 else 1) (.ite (.const _) (.const _))).congr fun i p => ?_
  · have := κ1 i
    simp only [φ, disc_eq_one (l.trans ((κl i).2.1.trans (κR i)))]
    grw [← near (x := (κ i)⁻¹ • u) (by grw [mem_closedBall_zero_iff, norm_smul_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), l, (div_le_iff₀ δ0).1 (κl i).2.2])]
    apply le_of_eq; field_simp
  · exact (abs_eq_zero.2 (by simp [Ψ, Finset.mul_sum, mul_assoc])).trans_le (mul_nonneg (by linarith) ((T.thinStandardScales g0 hg y₂ Ψ).e_nonneg i p))
  · split_ifs with k
    exacts [by simp [horo, k, first_zero _ (h.pos i), Atoms.age], by rw [e i k, one_mul]]
end Grand.Ample.Inner
