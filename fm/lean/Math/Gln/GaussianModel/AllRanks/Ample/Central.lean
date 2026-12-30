import Gln.GaussianModel.AllRanks.Ample.Balls
import Gln.GaussianModel.AllRanks.HodgeSign.BallMass
import Gln.GaussianModel.AllRanks.Chart.Cover
import Gln.GaussianModel.AllRanks.EntryTimes.Atoms
noncomputable section
namespace Grand.Ample.Inner
open Limit Entry Tube Real MeasureTheory 𝔸
variable {n d : ℕ} {c : Chain n} {N N' N₀ : Window} {R R' r t t' κ κ' : ℝ}

structure Mid (R : ℝ) (c : Chain n) (N : Window) (t : ℝ) : Prop where
  two : 2 ≤ R
  den : N.den ≤ R
  mem : t ∈ c.times N.mod
  spaced : (c.ball N t).Spaced R
  radius : spread c t ≤ R
  late : (c.ball N t).Spans R ∨ 1 ≤ R * spread c t

theorem le_pow (two : 2 ≤ R) (k : ℕ) (h : k ≠ 0 := by simp) : R ≤ R ^ k := le_self_pow₀ (by linarith) h

theorem pow_le (two : 2 ≤ R) (a b : ℕ) (h : a ≤ b := by omega) : R ^ a ≤ R ^ b := pow_le_pow_right₀ (by linarith) h

theorem spread_sq (c : Chain n) (N t) : spread c t ^ 2 = (c.ball N t).q'.trace := by rw [q'_ball, spread, sq_sqrt (blur_nonneg c t).trace_nonneg]

theorem Mid.of_moderate (two : 2 ≤ R) (den : N.den ≤ R) (m : t ∈ c.times N.mod) (h : Moderate R (c.ball N t))
    (l : (c.ball N t).Spans R ∨ 1 ≤ R ^ 2 * spread c t) : Mid (R ^ 5) c N t :=
  have k := le_pow two 5
  ⟨two.trans k, den.trans k, m, (spaced_of_moderate (by linarith) h).mono (by rw [pow_add R 2 3]; gcongr; nlinarith [sq_nonneg R]),
    le_trans (by rw [spread, ← q'_ball c N]; exact h.1) k, l.imp (·.mono k) fun l => l.trans (mul_le_mul_of_nonneg_right (pow_le two 2 5) (spread_nonneg ..))⟩

theorem Mid.of_central (two : 2 ≤ R) (den : N.den ≤ R) (l : r ≤ R) (m : t ∈ c.times N.mod) (h : Central r (c.ball N t)) : Mid (R ^ 5) c N t := by
  have k := moderate_mono h.moderate h.pos l
  refine .of_moderate two den m k (h.late.imp (·.mono l) fun e => e.trans ?_)
  have := spread_nonneg c t
  grw [← spread_sq, l, sq, sq, mul_assoc]; gcongr; rw [spread, ← q'_ball c N]; exact k.1

theorem embeds_scale (s : c.z = 0) (m : t ∈ c.times N.mod) (m' : t' ∈ c.times N'.mod) {a : ℕ} (ne : a ≠ 0)
    (h : ∀ x ∈ c.group N.mod t, a • x ∈ c.group N'.mod t') : (c.ball N t).Embeds (c.ball N' t') ((a * N'.den) ^ 2) := by
  have := NeZero.ne (N.den : ℝ)
  convert (isSharp_of_z s N t).embeds (isSharp_of_z s N' t') (a := a * N.den) (by positivity) fun x k => ?_ using 2
  · field_simp
  rw [c.points_ball N s m] at k; rw [c.points_ball N' s m']
  obtain ⟨y, u, v⟩ := k
  obtain ⟨b, hb⟩ := (Window.exists_inCell (N := N') (y := a • N.den • y)).2 (nsmul_mem (mem_lattice.2 fun i => (mem_multiples_iff (by simp [NeZero.ne])).2 (by
    simpa [Nat.cast_smul_eq_nsmul] using nsmul_mem ((mem_multiples_iff (by simp [NeZero.ne])).1 (mem_lattice.1 (Window.exists_inCell.1 ⟨_, u⟩) i)) N'.den)) a)
  exact ⟨(a • N.den • x.1, b), ⟨_, hb, h _ (nsmul_mem v N.den)⟩, by simp only [mul_smul, Nat.cast_smul_eq_nsmul]⟩

theorem embeds_blurred (s : 0 < c.z) (N N') (one : 1 ≤ R) (l : exp ((t - t') / c.z) ≤ R) : (c.ball N t).Embeds (c.ball N' t') (R ^ 2) := by
  obtain ⟨j, b, h⟩ := c.exists_isBlurred s
  refine ⟨j, j, _, _, (h.ball_eq N t).symm, (h.ball_eq N' t').symm, 1, by simp, fun v => ?_⟩
  have e (x y : ℝ) : (b.flow y).Q = form (b.flow x).g ((exp (y - x) ^ 2)⁻¹ • (b.flow x).q) (exp (y - x) ^ 2 • (b.flow x).q') := by
    simp only [BallForms.Q, BlurredBall.flow, BallForms.flow, smul_smul, sq, ← exp_add, ← exp_neg]; ring_nf
  rw [ofInt_one, Matrix.one_mulVec]
  change quad (b.flow _).Q v ≤ _ * quad (b.flow _).Q v
  rcases le_total (t / c.z) (t' / c.z) with k | k
  · rw [e (t / c.z) (t' / c.z)]
    exact (form_flow_le _ (b.flow _).q_nonneg (b.flow _).q'_nonneg (one_le_pow₀ (one_le_exp (by linarith))) v).trans
      (le_mul_of_one_le_left (Tube.quad_nonneg (b.flow _).Q_posDef.posSemidef v) (one_le_pow₀ one))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_nonneg _) l 2) (Tube.quad_nonneg (b.flow _).Q_posDef.posSemidef v))
    rw [e (t' / c.z) (t / c.z), sub_div]
    exact le_form_flow _ _ (b.flow _).q'_nonneg (one_le_pow₀ (one_le_exp (by linarith))) v

namespace Mid
theorem mono (h : Mid R c N t) (l : R ≤ R') : Mid R' c N t := ⟨h.two.trans l, h.den.trans l, h.mem, h.spaced.mono l, h.radius.trans l,
  h.late.imp (·.mono l) fun k => k.trans (mul_le_mul_of_nonneg_right l (spread_nonneg ..))⟩

theorem moderate (h : Mid R c N t) : Moderate (R ^ 2) (c.ball N t) := by
  have := h.two
  have := spread_nonneg c t
  refine moderate_of_spaced (by positivity) (by positivity) h.spaced (by rw [← spread_sq]; gcongr; exact h.radius.trans (le_pow h.two 2)) ?_
  grw [h.den]; linarith [pow_le h.two 3 4]

theorem mid_pow_five_of_le_of_moderate (h : Mid R c N t) (l : t ≤ t') (m : t' ∈ c.times N.mod) (k : Moderate R (c.ball N t')) : Mid (R ^ 5) c N t' :=
  of_moderate h.two h.den m k (h.late.imp (precedes m l).spans fun e => e.trans (mul_le_mul (le_pow h.two 2) (spread_mono c l) (spread_nonneg ..) (sq_nonneg R)))

theorem transfer (h : Mid R c N t) (den : N'.den ≤ R) (m : t' ∈ c.times N'.mod) (u : (c.ball N t).Embeds (c.ball N' t') (κ ^ 2))
    (v : (c.ball N' t').Embeds (c.ball N t) (κ' ^ 2)) (a : |κ| ≤ R ^ 2) (b : |κ'| ≤ R ^ 2) (x : spread c t' ≤ R * spread c t) (y : spread c t ≤ R * spread c t') :
    Mid (R ^ 5) c N' t' := by
  have two := h.two
  have := spread_nonneg c t'
  refine ⟨two.trans (le_pow two 5), den.trans (le_pow two 5), m, (v.spaced (by linarith) h.spaced).mono (by grw [← sq_abs, b]; linarith),
    by grw [x, h.radius, ← sq, pow_le two 2 5], h.late.imp (fun s => (u.spans (sq_nonneg _) s).mono (by grw [← sq_abs, a]; linarith)) fun e => e.trans ?_⟩
  grw [y, ← pow_le two 2 5]; linarith

theorem mid_pow_modulusChangeTime (h : Mid R c N t) (den : N'.den ≤ R) : Mid (R ^ 5) c N' (c.modulusChangeTime N.mod N'.mod t) := by
  have m := c.timeChange_mem_times _ N'.mod h.mem
  have v := ball_embeds_timeChange N' N m
  rw [c.timeChange_timeChange _ _ _ h.mem, c.timeChange_self _ h.mem] at v
  have e : spread c (c.modulusChangeTime N.mod N'.mod t) = spread c t := by
    rcases c.z_nonneg.eq_or_lt' with s | s
    exacts [by simp only [spread_of_sharp s], by rw [c.timeChange_eq_of_z_pos _ _ s]]
  have l := le_mul_of_one_le_left (spread_nonneg c t) (one_le_two.trans h.two)
  exact h.transfer den m (ball_embeds_timeChange N N' h.mem) v (by simpa using den.trans (le_pow h.two 2)) (by simpa using h.den.trans (le_pow h.two 2)) (by rwa [e]) (by rwa [e])

theorem near (h : Mid R c N t) (den : N'.den ≤ R) (m : t' ∈ c.times N'.mod) (ne : d ≠ 0) (l : d ≤ R) (u : ∀ x ∈ c.group N.mod t, d • x ∈ c.group N'.mod t')
    (v : ∀ x ∈ c.group N'.mod t', d • x ∈ c.group N.mod t) (e : |t - t'| = |c.anomaly d|) : Mid (R ^ 5) c N' t' := by
  have two := h.two
  rcases c.z_nonneg.eq_or_lt' with s | s
  · exact h.transfer den m (embeds_scale s h.mem m ne u) (embeds_scale s m h.mem ne v) (by grw [abs_of_nonneg (by positivity), l, den, sq])
      (by grw [abs_of_nonneg (by positivity), l, h.den, sq]) (by simp [spread_of_sharp s]) (by simp [spread_of_sharp s])
  have k {x} (e : |x| = |c.anomaly d|) : exp (x / c.z) ≤ R := by
    grw [le_abs_self x, e, c.anomaly_nat ne, atom_zp_eq_zero_of_z_pos s, zero_sub, abs_neg, abs_of_nonneg (by positivity), mul_div_cancel_left₀ _ s.ne', exp_log (by positivity), l]
  have e' := (abs_sub_comm ..).trans e
  have a : |R| ≤ R ^ 2 := (abs_of_nonneg (by linarith)).trans_le (le_pow two 2)
  exact h.transfer den m (embeds_blurred s _ _ (by linarith) (k e)) (embeds_blurred s _ _ (by linarith) (k e')) a a
    ((spread_eq c t' t).trans_le (mul_le_mul_of_nonneg_right (k e') (spread_nonneg ..))) ((spread_eq c t t').trans_le (mul_le_mul_of_nonneg_right (k e) (spread_nonneg ..)))

theorem scale (e : N'.mod = d * N.mod) (l : d ≤ R) (den : N.den ≤ R) (den' : N'.den ≤ R) :
    (Mid R c N' t → Mid (R ^ 5) c N (t + c.anomaly d)) ∧ (Mid R c N (t + c.anomaly d) → Mid (R ^ 5) c N' t) := by
  have ne : d ≠ 0 := left_ne_zero_of_mul (e ▸ NeZero.ne N'.mod)
  have m : t ∈ c.times N'.mod ↔ _ := e ▸ c.mem_times_mul N.mod ne
  have u (x) (h : x ∈ c.group N'.mod t) := nsmul_mem (c.group_mul_le N.mod ne t (e ▸ h : x ∈ _)) d
  have v (x) (h : x ∈ c.group N.mod (t + c.anomaly d)) : d • x ∈ c.group N'.mod t := by rwa [e, ← Nat.cast_smul_eq_nsmul ℚ, c.smul_mem_group_mul _ ne]
  exact ⟨fun h => h.near den (m.1 h.mem) ne l u v (by simp), fun h => h.near den' (m.2 h.mem) ne l v u (by simp)⟩
end Mid

def tube (N : Window) (R : ℝ) (c : Chain n) : ℝ := R * (c.z + stay N R c)

theorem tube_nonneg (h : 0 ≤ R) : 0 ≤ tube N R c := mul_nonneg h (add_nonneg c.z_nonneg (stay_nonneg ..))

theorem mul_tube_le (h : 0 ≤ R) (one : 1 ≤ r) (l : r * R ≤ R') : r * tube N R c ≤ tube N R' c := by
  rw [tube, ← mul_assoc]
  exact mul_le_mul l (add_le_add_right (stay_mono (by nlinarith) c) _) (add_nonneg c.z_nonneg (stay_nonneg ..)) (by nlinarith)

theorem tube_mono (h : 0 ≤ R) (l : R ≤ R') : tube N R c ≤ tube N R' c := by simpa using mul_tube_le (N := N) (c := c) h le_rfl (R' := R') (by simpa)

variable (n) in
theorem exists_sub_le : ∃ C : ℕ, ∀ {R : ℝ} {c : Chain n} {N t t'}, Mid R c N t → Mid R c N t' → t' - t ≤ tube N (R ^ C) c := by
  obtain ⟨C, H⟩ := AtomicBall.exists_shapeLE n
  refine ⟨C + 2, fun {R c N t t'} h h' => ?_⟩
  have two := h.two
  have z := c.z_nonneg
  have s0 := stay_nonneg N (R ^ (C + 2)) c
  obtain s | s := h.late
  · refine le_trans ?_ (le_mul_of_one_le_left (add_nonneg z s0) (one_le_pow₀ (by linarith)))
    grw [← z, zero_add, stay_eq]
    refine le_trans (by simp) (measureReal_mono (s₁ := Set.Icc t t') (fun u m => ?_) (volume_heightLE c N _))
    have k := c.isLowerSet_times _ m.2 h'.mem
    refine ⟨k, ((H N _ R two (.inl ⟨(precedes h'.mem m.2).spaced (by linarith) h'.spaced, (precedes k m.1).spans s⟩)).mono (pow_le two _ _)).heightLE fun v => ?_⟩
    rw [q'_ball]
    exact (quad_le_trace (blur_nonneg c u) v).trans (mul_le_mul_of_nonneg_right ((sqrt_le_iff.1 ((spread_mono c m.2).trans h'.radius)).2.trans (pow_le two _ _)) (dot_nonneg v))
  have p : 0 < c.z := z.lt_of_ne' fun e => by norm_num [spread_of_sharp e] at s
  have l : (t' - t) / c.z ≤ R ^ 2 := by
    have := (spread_eq c t' t).ge.trans h'.radius
    nlinarith [add_one_le_exp ((t' - t) / c.z), exp_pos ((t' - t) / c.z)]
  grw [(div_le_iff₀ p).1 l, tube, ← s0, add_zero, pow_le two 2 (C + 2)]

variable (n) in
theorem exists_sub_le_base : ∃ C : ℕ, ∀ {R : ℝ} {c : Chain n} {N N₀ : Window} {t t'}, N₀.mod ∣ N.mod → N.size ≤ R → N₀.size ≤ R → Mid R c N t → Mid R c N t' →
    t' - t ≤ tube N₀ (R ^ C) c := by
  obtain ⟨C, H⟩ := exists_sub_le n
  refine ⟨5 * C, fun {R c N N₀ t t'} ⟨d, e⟩ s s₀ h h' => ?_⟩
  have k {t} (h : Mid R c N t) := (Mid.scale (e.trans (mul_comm ..))
    (((Nat.cast_le.2 (Nat.le_of_dvd (NeZero.pos N.mod) (Dvd.intro_left _ e.symm))).trans (mod_le_size N)).trans s) ((den_le_size _).trans s₀) h.den).1 h
  simpa [pow_mul] using H (k h) (k h')

theorem before_sub {M : ℕ} [NeZero M] (m : t ∈ c.times M) (m' : t' ∈ c.times M) (φ) :
    c.before M t' φ - c.before M t φ = φ 0 * (t' - t) + ∫ r in t..t', c.mass M r φ - φ 0 := by
  rw [← intervalIntegral.integral_Iic_sub_Iic (c.integrableOn_Iic M m φ) (c.integrableOn_Iic M m' φ), Chain.before, Chain.before]; ring

variable (n) in
theorem exists_shrink_le : ∃ k C : ℕ, ∀ {R : ℝ} {c : Chain n} {N N₀ : Window} {t} {d : ℕ} {φ : Test (Fin n) ℝ}, N₀.mod ∣ N.mod → N.size ≤ R → N₀.size ≤ R → Mid R c N t →
    d ≠ 0 → d ≤ R → N.Fits φ → |c.before N.mod t (Chain.shrink d φ) - φ 0 * c.anomaly d - c.before N.mod t φ| ≤ φ.seminorm k * tube N₀ (R ^ C) c := by
  obtain ⟨C, H⟩ := exists_sub_le_base n
  obtain ⟨k, D, K⟩ := HodgeSignConclusion.mass_le n
  have main {R : ℝ} {c : Chain n} {N N₀ : Window} {t t'} (dv : N₀.mod ∣ N.mod) (s : N.size ≤ R) (s₀ : N₀.size ≤ R) (h : Mid R c N t) (h' : Mid R c N t')
      {φ : Test (Fin n) ℝ} (fit : N.Fits φ) : |c.before N.mod t' φ - c.before N.mod t φ| ≤ φ.seminorm k * tube N₀ (R ^ (D + 2 + C)) c := by
    wlog l : t ≤ t' generalizing t t'
    · rw [abs_sub_comm]; exact this h' h (le_of_not_ge l)
    have two := h.two
    have p := φ.seminorm_nonneg k
    have z : |φ 0| ≤ φ.seminorm k := by simpa using φ.le_seminorm k 0
    have b := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun r => c.mass N.mod r φ - φ 0) (a := t) (b := t') (C := R ^ D * φ.seminorm k + φ.seminorm k) fun r m => by
      rw [Set.uIoc_of_le l] at m
      rw [c.mass_eq_ball N (c.isLowerSet_times _ m.2 h'.mem) fit, ← big_eq two]
      exact (abs_sub _ _).trans (add_le_add ((le_mul_of_one_le_left (abs_nonneg _) (by simp)).trans (K ((precedes h'.mem m.2).spaced (by linarith) h'.spaced) s φ)) z)
    have one : 1 ≤ R ^ D := one_le_pow₀ (by linarith)
    grw [before_sub h.mem h'.mem, abs_add_le, abs_mul, z, ← Real.norm_eq_abs (∫ _ in _.._, _), b, abs_of_nonneg (sub_nonneg.2 l), H dv s s₀ h h',
      ← mul_tube_le (R := R ^ C) (R' := R ^ (D + 2 + C)) (r := R ^ D + 2) (by positivity) (by linarith) (by rw [pow_add, pow_add]; gcongr; nlinarith [show 4 ≤ R ^ 2 by nlinarith])]
    linarith
  refine ⟨k, 5 * 5 * (D + 2 + C), fun {R c N N₀ t d φ} dv s s₀ h ne l fit => ?_⟩
  have : NeZero d := ⟨ne⟩
  have u := (Mid.scale (N' := .of N.den (d * N.mod)) (t := t - c.anomaly d) (c := c) rfl l h.den h.den).2 (by simpa)
  have le : R ≤ (R ^ 5) ^ 5 := (le_pow h.two 5).trans (le_pow u.two 5)
  have := main dv (s.trans le) (s₀.trans le) (h.mono le) (u.mid_pow_modulusChangeTime (N' := N) u.den) fit
  rw [c.before_timeChange _ _ u.mem] at this
  rw [pow_mul, pow_mul]; convert this using 3
  have e := (measurePreserving_add_right volume (c.anomaly d)).setIntegral_preimage_emb (measurableEmbedding_addRight _)
    (fun r => c.mass N.mod r (Chain.shrink d φ) - φ 0) (Set.Iic t)
  simp only [Set.preimage_add_const_Iic, ← c.mass_mul _ ne] at e
  simp only [Chain.before, Chain.shrink_apply (Nat.cast_ne_zero.2 ne), smul_zero, ← e]; ring
end Grand.Ample.Inner
