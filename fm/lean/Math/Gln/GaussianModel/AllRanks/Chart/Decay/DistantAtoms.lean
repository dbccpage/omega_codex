import Gln.GaussianModel.AllRanks.Chart.Cuts
import Gln.GaussianModel.AllRanks.HodgeSign.BallMass
import Gln.GaussianModel.AllRanks.EntryTimes.Analysis.Integrals

noncomputable section

namespace Grand.Tube

open MeasureTheory Matrix Real Limit AtomicBall
open HodgeSignConclusion (bellMass bellMass_nonneg abs_bell_le)
open BallForms (gauss)

variable {n j : ℕ} {N : Window} {c : Chain n} {B B' : AtomicBall n N} {R T K a t t₀ : ℝ} {ψ θ : (Fin n → 𝔸) → ℝ}

def Misses (B : AtomicBall n N) (T : ℝ) (ψ : (Fin n → 𝔸) → ℝ) : Prop :=
  ∃ j, ∃ f : FramedBall n N j, f.ball = B ∧ ∀ u ≠ 0, quad f.Q (f.coord u) < T → ∀ x, ψ (N.point (x, (f.addr u).2)) = 0

theorem Misses.mono {T'} (h : Misses B T ψ) (l : T' ≤ T) (e : ∀ x, ψ x = 0 → θ x = 0) : Misses B T' θ :=
  let ⟨j, f, a, b⟩ := h; ⟨j, f, a, fun u z k x => e _ (b u z (k.trans_le l) x)⟩

theorem misses_sharp (s : B.IsSharp) : Misses B T ψ ↔ ∀ y ∈ B.points, y ≠ 0 → ‖y.1‖ ^ 2 < T → ∀ x, ψ (N.point (x, y.2)) = 0 := by
  have k {j} {f : FramedBall n N j} (s : f.ball.IsSharp) (u) : quad f.Q (f.coord u) = ‖(f.addr u).1‖ ^ 2 := by
    rw [isSharp_ball] at s
    rw [BallForms.Q, s.1, s.2, quad_form_sharp, Entry.norm_sq_eq_dot]; rfl
  constructor
  · rintro ⟨j, f, rfl, h⟩
    rw [points_ball]
    rintro _ ⟨u, rfl⟩ z l
    exact h u (ne_zero_of_map z) ((k s u).trans_lt l)
  · obtain ⟨j, f, rfl⟩ := B.exists_frame
    exact fun h => ⟨j, f, rfl, fun u z l => h _ ((points_ball f).ge ⟨u, rfl⟩) ((map_ne_zero_iff _ s.injective).2 z) (k s u ▸ l)⟩

theorem quad_le_move (f : FramedBall n N j) (h : a ≤ 0) (t) : quad f.Q t ≤ quad (f.move a).Q t := by
  simpa [BallForms.Q, FramedBall.move, BallForms.flow, smul_smul, ← exp_add] using
    form_flow_le f.g (f.move a).q_nonneg (f.move a).q'_nonneg (one_le_exp (x := -2 * a) (by linarith)) t

theorem Misses.earlier (h : Misses (c.ball N t₀) T ψ) (m : t₀ ∈ c.times N.mod) (l : t ≤ t₀) : Misses (c.ball N t) T ψ := by
  rcases c.z_nonneg.eq_or_lt' with s | s
  · rw [misses_sharp (isSharp_of_z s ..)] at h ⊢; exact fun y e => h y (points_mono s m l e)
  obtain ⟨j, f, e, h⟩ := h
  rw [ball_eq_move s N t₀, ← e]
  exact ⟨j, _, (move_ball f _).symm, fun u z k => h u z ((quad_le_move f (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 l) s.le) _).trans_lt k)⟩

theorem Misses.near (h : Misses (c.ball N t₀) T ψ) (k : (c.ball N t₀).ShapeLE R) (m₀ : t₀ ∈ c.times N.mod) (m : t ∈ c.times N.mod) (o : 0 ≤ T)
    (d : (c.ball N t).density < 2 * (c.ball N t₀).density) : (c.ball N t).Spaced (4 * R) ∧ Misses (c.ball N t) (T / 4) ψ := by
  have r := k.one_le
  have w := h.mono (by linarith : T / 4 ≤ T) fun _ => id
  rcases le_total t t₀ with l | l
  · exact ⟨((precedes m₀ l).spaced (by linarith) k.spaced).mono (by linarith), w.earlier m₀ l⟩
  refine ⟨(((precedes m l).reverse k.rank_eq zero_le_two d.le).spaced (by linarith) k.spaced).mono (by linarith), ?_⟩
  rcases c.z_nonneg.eq_or_lt' with s | s
  · rwa [(isSharp_of_z s N t₀).eq_of_density (isSharp_of_z s N t) (points_mono s m l) d]
  obtain ⟨j, f, e, h⟩ := h
  obtain rfl : j = n := by simpa [← e] using k.rank_eq
  have p := div_nonneg (sub_nonneg.2 l) s.le
  rw [ball_eq_move s N t₀ t, ← e, move_ball] at d ⊢
  generalize (t - t₀) / c.z = a at p d ⊢
  refine ⟨j, _, rfl, fun u z k => h u z ?_⟩
  rw [density_ball, density_ball, mul_left_comm] at d
  have v : f.Q.det ≤ 2 ^ 2 * (f.move a).Q.det :=
    (Coord.det_le_iff f.proper.posDef (f.move a).proper.posDef zero_le_two).2 (lt_of_mul_lt_mul_left d (Nat.cast_nonneg _)).le
  have q := quad_mul_det_le (f.move a).Q_posDef f.Q_posDef.1 (fun t => by
    have := f.proper.flow_le (one_le_exp (x := 2 * a) (by linarith)) t
    rwa [← BallForms.coords_flow] at this) ((f.move a).coord u)
  refine lt_of_mul_lt_mul_right (q.trans_lt ?_) (f.move a).Q_posDef.det_pos.le
  linarith [mul_le_mul_of_nonneg_left v (quad_nonneg (f.move a).Q_posDef.posSemidef ((f.move a).coord u)), mul_lt_mul_of_pos_right k (f.move a).Q_posDef.det_pos]

theorem bellMass_le_one (q : Matrix (Fin n) (Fin n) ℝ) : bellMass q ≤ 1 := by
  simpa [bellMass] using le_of_abs_le (norm_integral_le_of_norm_le_const (μ := gauss q) (f := fun v => exp (-π * ‖v‖ ^ 2)) (.of_forall fun v => abs_bell_le ‖v‖))

variable (n) in
theorem exists_sum_le : ∃ C : ℕ, ∀ {N j R K} {f : FramedBall n N j} {g : f.Atom → ℝ}, f.ball.Spaced R → N.size ≤ R →
    (∀ u, (1 + √(quad f.Q (f.coord u))) ^ (n + 2) * |g u| ≤ K) → Summable g ∧ |∑' u, g u| ≤ big R ^ C * K := by
  obtain ⟨C, h⟩ := Bounded.exists_le (R := fun R : ℝ => R) (b := fun R => R ^ n * (2 * (2 * R ^ 2 + 1) ^ n)) (by have := Bounded.self (R := fun T : ℝ => T); bounded)
  exact ⟨C, fun s l k => (HodgeSignConclusion.sum_atoms_le s l k).imp_right fun e => e.trans (mul_le_mul_of_nonneg_right (h _) (le_trans (by positivity) (k 0)))⟩

variable (n) in
theorem exists_others_le : ∃ C : ℕ, ∀ {N j R K a} {f : FramedBall n N j} {ψ : Test (Fin n) ℝ}, f.ball.Spaced R → N.size ≤ R → 0 ≤ K →
    (∀ u ≠ 0, (1 + √(quad f.Q (f.coord u))) ^ (n + 2) * |(f.flow a).m (f.coord u) fun x => ψ (N.point (x, (f.addr u).2))| ≤ K) →
    |(f.ball.move a).mass ψ - (f.ball.move a).zeroMass (ψ.slice 0)| ≤ big R ^ C * K := by
  classical
  refine (exists_sum_le n).imp fun C h N j R K a f ψ s l o k => ?_
  obtain ⟨u, v⟩ := h (K := K) (g := Function.update (fun u => (f.flow a).m (f.coord u) fun x => ψ (N.point (x, (f.addr u).2))) 0 0) s l fun u => by
    rcases eq_or_ne u 0 with rfl | z
    · rwa [Function.update_self, abs_zero, mul_zero]
    · rw [Function.update_of_ne z]; exact k u z
  refine le_of_eq_of_le (congrArg abs (sub_eq_of_eq_add' ?_)) v
  rw [move_ball, mass_ball]
  refine (Summable.tsum_eq_add_tsum_ite' 0 u).trans (congrArg₂ _ ?_ (by simp only [Function.update_apply]))
  simp only [map_zero, BallForms.m]
  simp [BallForms.quad, zeroMass, Window.point, FramedBall.move]

theorem m_flow_le (F : BallForms n j) (t a) {f : Euc (Fin n) → ℝ} (hf : Continuous f) (l : ∀ u, |f u| ≤ K * exp (-π * (‖u‖ / exp a) ^ 2)) :
    |(F.flow a).m t f| ≤ K * exp (-π * quad F.Q t / exp a ^ 2) * bellMass F.q' := by
  refine le_of_eq_of_le ?_ (HodgeSignConclusion.atom_le F.g F.q F.q'_nonneg t hf (exp_pos a) l)
  have e : exp a ^ 2 = exp (2 * a) := by rw [← exp_nat_mul]; rfl
  change |exp (-π * quad (exp (-2 * a) • F.q) t) * _| = _
  rw [e, quad_smul, neg_mul 2, exp_neg, inv_mul_eq_div, mul_div_assoc]; rfl

variable (n) in
theorem exists_early_le : ∃ C : ℕ, ∀ {N R T K a} {B : AtomicBall n N} {ψ : Test (Fin n) ℝ}, B.Spaced R → N.size ≤ R → Misses B T ψ → 1 ≤ T → a ≤ 0 →
    (∀ x, |ψ x| ≤ K) → (∀ x, ψ x ≠ 0 → 2 * ‖𝔸.real x‖ ^ 2 ≤ T) →
    |(B.move a).mass ψ - (B.move a).zeroMass (ψ.slice 0)| ≤ big R ^ C * K * exp (-T / 4) * exp a := by
  obtain ⟨C, h⟩ := exists_others_le n
  obtain ⟨D, hD⟩ := exists_le_big_pow (exp ((n + 2 : ℕ) ^ 2))
  refine ⟨C + D, ?_⟩
  rintro N R T K a _ ψ s l ⟨j, f, rfl, m⟩ o e b r
  have K0 := (abs_nonneg _).trans (b 0)
  have R0 := big_pos R
  refine (h (K := exp ((n + 2 : ℕ) ^ 2) * (K * exp (-T / 4) * exp a)) s l (by positivity) fun u z => ?_).trans (by grw [hD R]; apply le_of_eq; ring)
  rcases lt_or_ge (quad f.Q (f.coord u)) T with q | q
  · simp only [m u z q, BallForms.m, integral_zero, mul_zero, abs_zero]; positivity
  have σ : 1 ≤ (exp a ^ 2)⁻¹ ∧ -4 * a ≤ (exp a ^ 2)⁻¹ := by
    rw [← inv_pow, ← exp_neg]; constructor <;> nlinarith [add_one_le_exp (-a), sq_nonneg (exp (-a) - 2)]
  grw [← HodgeSignConclusion.pow_le_exp (n + 2) (sqrt_nonneg (quad f.Q (f.coord u))), mul_assoc, sq_sqrt (by linarith)]
  gcongr
  refine (m_flow_le (K := K * exp (π * T / 2 / exp a ^ 2)) f.toBallForms (f.coord u) a (ψ.slice (N.lift (f.addr u).2)).continuous fun x => ?_).trans ?_
  · rcases eq_or_ne (ψ.slice (N.lift (f.addr u).2) x) 0 with w | w
    · rw [w, abs_zero]; positivity
    rw [mul_assoc, ← exp_add]
    refine (b (𝔸.vec x (N.lift (f.addr u).2))).trans (le_mul_of_one_le_right K0 (one_le_exp ?_))
    have : 0 ≤ T - 2 * ‖x‖ ^ 2 := sub_nonneg.2 (r (𝔸.vec x (N.lift (f.addr u).2)) w)
    exact le_of_le_of_eq (by positivity : 0 ≤ π * (T - 2 * ‖x‖ ^ 2) / 2 / exp a ^ 2) (by ring)
  grw [bellMass_le_one, mul_one, mul_comm (exp _)]
  simp only [mul_assoc K, ← exp_add]
  gcongr K * exp ?_
  simp only [div_eq_mul_inv _ (exp a ^ 2)]
  generalize (exp a ^ 2)⁻¹ = w at σ
  generalize quad f.Q (f.coord u) = Q at q
  have : 0 ≤ (Q - T / 2) * w := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right pi_gt_three.le this, mul_le_mul_of_nonneg_right q (zero_le_one.trans σ.1), mul_le_mul_of_nonneg_right o (zero_le_one.trans σ.1),
    mul_le_mul_of_nonneg_left σ.1 (by linarith : 0 ≤ Q)]

theorem m_bell_le (F : BallForms n j) (t) (k : ℕ) {w : ℝ} (o : 1 ≤ w) :
    (1 + √(quad F.Q t)) ^ k * F.m t (fun u => exp (-π * (‖u‖ / w) ^ 2)) ≤ exp (k ^ 2) * w ^ (k + n) * bellMass F.q' := by
  have p : 0 < w := by linarith
  have q := F.q'_nonneg.smul (sq_nonneg w⁻¹)
  have e : w ^ 2 • w⁻¹ ^ 2 • F.q' = F.q' := by rw [inv_pow, smul_inv_smul₀ (by positivity)]
  have a := le_of_abs_le (HodgeSignConclusion.atom_le (f := fun u => exp (-π * (‖u‖ / w) ^ 2)) (K := 1) F.g (w ^ 2 • F.q) q t (by fun_prop) p (by simp))
  rw [e, quad_smul, mul_div_assoc, mul_div_cancel_left₀ _ (by positivity), one_mul] at a
  have b := form_flow_le F.g (F.q_nonneg.smul (sq_nonneg w)) q (one_le_pow₀ (n := 2) o) t
  rw [e, inv_smul_smul₀ (by positivity)] at b
  have c := Entry.integral_gauss_le q (f := fun v => exp (-π * ‖v‖ ^ 2)) (by fun_prop) (fun _ => (exp_pos _).le) (fun _ => le_of_abs_le (abs_bell_le _)) o
  rw [← Entry.integral_gauss_smul q (f := fun v => exp (-π * ‖v‖ ^ 2)) (by fun_prop), e] at c
  have z := quad_nonneg F.Q_posDef.posSemidef t
  have y := bellMass_nonneg (q := F.q')
  calc _ ≤ (w * (1 + √(quad F.Q t) / w)) ^ k * (exp (-((√(quad F.Q t) / w) ^ 2)) * (w ^ n * bellMass F.q')) := by
        refine mul_le_mul_of_nonneg (by gcongr; rw [mul_add, mul_div_cancel₀ _ p.ne']; linarith) (a.trans (mul_le_mul ?_ c bellMass_nonneg (exp_pos _).le))
          (by positivity) (by positivity)
        rw [div_pow, sq_sqrt z, ← neg_div]; gcongr; unfold BallForms.Q at z ⊢; nlinarith [pi_gt_three]
    _ ≤ _ := by grw [← HodgeSignConclusion.pow_le_exp k (x := √(quad F.Q t) / w) (by positivity)]; apply le_of_eq; rw [mul_pow]; ring

variable (n) in
theorem exists_m_le (k : ℕ) : ∃ l : ℕ, ∃ C > 0, ∀ {j} (F : BallForms n j) (t) {f : Euc (Fin n) → ℝ} {K}, (∀ u, (1 + ‖u‖) ^ l * |f u| ≤ K) →
    (1 + √(quad F.Q t)) ^ k * |F.m t f| ≤ C * K * bellMass F.q' := by
  refine ⟨k + n + 1, exp π * 2 ^ (k + n + 1) * exp (k ^ 2) * 2, by positivity, fun {j} F t f K h => ?_⟩
  have K0 : 0 ≤ K := le_trans (by positivity) (h 0)
  have y := bellMass_nonneg (q := F.q')
  let g (i : ℕ) (v) := K * exp π * 2 ^ (k + n + 1) / (2 ^ i) ^ (k + n + 1) *
    ((1 + √(quad F.Q t)) ^ k * (exp (-π * F.quad t) * exp (-π * (‖F.pos t + v‖ / 2 ^ i) ^ 2)))
  have a (i) : ∫⁻ v, .ofReal (g i v) ∂gauss F.q' ≤ .ofReal (exp π * 2 ^ (k + n + 1) * exp (k ^ 2) * K * bellMass F.q' * (1 / 2) ^ i) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((((Entry.integrable_of_abs_le (by fun_prop) fun _ => abs_bell_le _).const_mul _).const_mul _).const_mul _)
      (.of_forall fun _ => by positivity)]
    simp only [integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (m_bell_le F t k (one_le_pow₀ (n := i) one_le_two)) (by positivity)).trans_eq ?_)
    rw [div_pow, one_pow, pow_succ (2 ^ i)]; field_simp
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← abs_of_nonneg (a := (1 + √(quad F.Q t)) ^ k) (by positivity), ← abs_mul, ← enorm_eq_ofReal_abs]
  simp only [BallForms.m, ← integral_const_mul]
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono (g := fun v => ∑' i, .ofReal (g i v)) fun v => ?_).trans ?_)
  · obtain ⟨i, u, w⟩ := exists_nat_pow_near (x := 1 + ‖F.pos t + v‖) (by simp) one_lt_two
    refine le_trans ?_ (ENNReal.le_tsum (i + 1))
    rw [enorm_eq_ofReal_abs, abs_mul, abs_mul, abs_exp, abs_of_nonneg (by positivity)]
    simp only [g, mul_left_comm (_ / _)]
    gcongr
    have : 1 ≤ exp π * exp (-π * (‖F.pos t + v‖ / 2 ^ (i + 1)) ^ 2) := by
      rw [← exp_add]; apply one_le_exp
      nlinarith [pi_pos, pow_le_one₀ (n := 2) (a := ‖F.pos t + v‖ / 2 ^ (i + 1)) (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc _ = (2 ^ i) ^ (k + n + 1) * |f (F.pos t + v)| * 1 * 2 ^ (k + n + 1) := by rw [pow_succ 2 i, mul_pow]; ring
      _ ≤ K * (exp π * exp (-π * (‖F.pos t + v‖ / 2 ^ (i + 1)) ^ 2)) * 2 ^ (k + n + 1) := by gcongr; grw [u]; exact h _
      _ = _ := by ring
  rw [lintegral_tsum fun i => by fun_prop]
  refine (ENNReal.tsum_le_tsum a).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
  congr 1; ring

variable (n) in
theorem exists_tail_le : ∃ C : ℕ, ∀ K : ℕ, ∃ l, ∃ M > 0, ∀ {N R T} {B : AtomicBall n N} {ψ : Test (Fin n) ℝ}, B.Spaced R → N.size ≤ R → Misses B T ψ → 0 < T →
    T ^ K * |B.mass ψ - B.zeroMass (ψ.slice 0)| ≤ M * big R ^ C * ψ.seminorm l * bellMass B.q' := by
  refine (exists_others_le n).imp fun C h K => ?_
  obtain ⟨l, M, o, k⟩ := exists_m_le n (2 * K + (n + 2))
  refine ⟨l, M, o, ?_⟩
  rintro N R T _ ψ s e ⟨j, f, rfl, m⟩ p
  have y := bellMass_nonneg (q := f.q')
  have w := ψ.seminorm_nonneg l
  rw [← le_div_iff₀' (by positivity), q'_ball, ← f.ball.move_zero]
  refine (h (K := M * ψ.seminorm l * bellMass f.q' / T ^ K) s e (by positivity) fun u z => ?_).trans_eq (by ring)
  rcases lt_or_ge (quad f.Q (f.coord u)) T with q | q
  · simp only [m u z q, BallForms.m, integral_zero, mul_zero, abs_zero]; positivity
  rw [le_div_iff₀' (by positivity), show f.flow 0 = f.toBallForms by simp [BallForms.flow], ← mul_assoc]
  refine le_trans ?_ (k f.toBallForms (f.coord u) fun x => ψ.le_seminorm l (N.point (x, (f.addr u).2)))
  rw [pow_add _ (2 * K), pow_mul]; gcongr
  nlinarith [sq_sqrt (p.le.trans q), sqrt_nonneg (quad f.Q (f.coord u))]

theorem exists_peak {f : ℝ → ℝ} {z : ℝ} (p : 0 < z) (o : 0 ≤ K) (h : ∀ t t₀, t ≤ t₀ → f t₀ ≠ 0 → |f t| ≤ K * exp ((t - t₀) / z)) :
    ∃ τ, ∀ t, ‖f t‖ ≤ K * exp (-|t - τ| / z) := by
  have k {t t₀} (a : f t ≠ 0) (b : f t₀ ≠ 0) : t₀ ≤ t + log (K / |f t|) * z := by
    wlog l : t ≤ t₀ generalizing t₀
    · exact (le_of_not_ge l).trans (this a le_rfl)
    have u := h t t₀ l b
    rw [← neg_sub, neg_div, exp_neg, le_mul_inv_iff₀' (exp_pos _), ← le_div_iff₀ (by positivity)] at u
    linarith [(div_le_iff₀ p).1 ((le_log_iff_exp_le ((exp_pos _).trans_le u)).2 u)]
  refine ⟨sSup f.support, fun t => ?_⟩
  rcases eq_or_ne (f t) 0 with a | a
  · rw [a, norm_zero]; positivity
  have w : 0 < K := (abs_pos.2 a).trans_le (by simpa using h t t le_rfl a)
  rw [Entry.peak_of_le (le_csSup (s := f.support) ⟨_, fun _ => k a⟩ a), ← neg_sub, neg_div, exp_neg, le_mul_inv_iff₀' (exp_pos _), norm_eq_abs,
    ← le_div_iff₀ (by positivity), ← le_log_iff_exp_le (by positivity), div_le_iff₀ p, sub_le_iff_le_add']
  exact csSup_le ⟨t, a⟩ fun _ => k a

theorem abs_integral_le_of_early {f : ℝ → ℝ} {z : ℝ} (p : 0 < z) (o : 0 ≤ K) (h : ∀ t t₀, t ≤ t₀ → f t₀ ≠ 0 → |f t| ≤ K * exp ((t - t₀) / z)) :
    |∫ t, f t| ≤ K * (2 * z) := by
  obtain ⟨τ, h⟩ := exists_peak p o h
  obtain ⟨i, v⟩ := (Entry.hasTotal_peak p τ).mul K
  simp only [mul_zero, zero_mul, sub_zero] at i v
  exact v ▸ norm_integral_le_of_norm_le i (.of_forall h)

variable (n) in
theorem exists_total_le : ∃ C : ℕ, ∀ {N} {R T K A : ℝ} {c : Chain n} {χ : AtomicBall n N → ℝ} {ψ : Test (Fin n) ℝ}, N.size ≤ R → 1 ≤ T → (∀ B, |χ B| ≤ A) →
    (∀ t ∈ c.times N.mod, χ (c.ball N t) ≠ 0 → (c.ball N t).Spaced R ∧ Misses (c.ball N t) T ψ) → (∀ x, |ψ x| ≤ K) →
    (∀ x, ψ x ≠ 0 → 2 * ‖𝔸.real x‖ ^ 2 ≤ T) →
    |c.total N fun B => χ B * B.mass ψ - χ B * B.zeroMass (ψ.slice 0)| ≤ A * (big R ^ C * K * exp (-T / 4)) * (2 * c.z) := by
  refine (exists_early_le n).imp fun C h N R T K A c χ ψ l o a m b r => ?_
  have K0 := (abs_nonneg _).trans (b 0)
  have A0 := (abs_nonneg _).trans (a 0)
  have R0 := big_pos R
  rw [total_eq (by rw [mass_zero, zeroMass_sharp isSharp_zero]; exact sub_self _)]
  simp only [← mul_sub]
  rcases c.z_nonneg.eq_or_lt' with s | s
  · rw [s, mul_zero, mul_zero, abs_nonpos_iff]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t e => mul_eq_zero.2 (or_iff_not_imp_left.2 fun z => ?_)
    refine abs_nonpos_iff.1 (ge_of_tendsto (mul_zero (big R ^ C * K * exp (-T / 4)) ▸ tendsto_exp_atBot.const_mul _) ((Filter.eventually_le_atBot 0).mono fun a w => ?_))
    simpa only [(isSharp_of_z s N t).move_eq] using h (m t e z).1 l (m t e z).2 o w b r
  rw [c.times_of_z_pos _ s, setIntegral_univ]
  refine abs_integral_le_of_early s (by positivity) fun t t₀ e z => ?_
  obtain ⟨u, v⟩ := m t₀ (mem_times_of_pos s ..) (left_ne_zero_of_mul z)
  rw [abs_mul, mul_assoc A, ball_eq_move s N t₀ t]
  exact mul_le_mul (a _) (h u l v o (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 e) s.le) b r) (abs_nonneg _) A0

end Grand.Tube
