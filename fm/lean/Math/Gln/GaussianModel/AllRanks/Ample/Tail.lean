import Gln.GaussianModel.AllRanks.Ample.BallCoordinates
import Gln.GaussianModel.AllRanks.Ample.Weights
import Gln.GaussianModel.AllRanks.HodgeSign.BallMass
noncomputable section
namespace Grand.Ample.Inner
open Limit Entry Tube Real MeasureTheory
variable {n j C k : ℕ} {c : Chain n} {N : Window} {B : AtomicBall n N} {h R r t y K ℓ : ℝ}

theorem le_of_atom (E : Estimates c C h) (two : 2 ≤ R) (s : N.size ≤ R) (m : t ∈ c.times N.mod) {f : FramedBall n N j} (e : f.ball = c.ball N t)
    {a} (ne : a ≠ 0) (l : len f a ≤ R ^ 2) : -(2 * R ^ (C + 1) * h) ≤ t := by
  obtain ⟨A⟩ : Nonempty (Atoms c N) := inferInstance
  obtain ⟨e, i, p, u, q⟩ := A.exists_embedding m e
  replace ne := (map_ne_zero_iff e i).2 ne
  have := E.pos
  have := c.z_nonneg
  rw [len] at l
  have a := (time_le_iff A (ρ := R) (by linarith)).2 ⟨(p _).1 ⟨a, rfl⟩, by rw [q]; nlinarith⟩ ne
  have b := E.le_time A two s ne (by rw [u]; exact le_of_sq_le_sq ((le_add_of_nonneg_left (f.zero_le_quad _)).trans l) (by linarith))
  grw [log_le_self (by linarith), E.z_le, show (C : ℝ) ≤ R ^ C from le_trans (mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two two C)] at a
  rw [pow_succ]; nlinarith [show 0 ≤ R ^ C * h by positivity]

theorem early_ball (E : Estimates c C h) (two : 2 ≤ R) (s : N.size ≤ R) (m : t ∈ c.times N.mod) (l : t < -(2 * R ^ (C + 1) * h)) : Early (R ^ 2) (c.ball N t) := by
  refine ⟨?_, fun j f e a k => congrArg Prod.fst (of_not_not fun ne => l.not_ge (le_of_atom E two s m e ne k) : a = 0)⟩
  have := E.pos
  rw [q'_ball, ← sqrt_le_one]
  exact (spread_mono c (by rw [pow_succ] at l; nlinarith [show 0 ≤ R ^ C * h by positivity])).trans (spread_early E two)

theorem Finer.Lowers.early {N' : Window} {fine : Finer N N'} {B'} (h : fine.Lowers B' B) (e : Early r B') : Early r B := by
  obtain ⟨j, f, rfl, rfl⟩ := h
  refine ⟨e.1, fun j' g k a l => ?_⟩
  obtain ⟨-, i, hi⟩ := FramedBall.ball_eq_iff.1 k.symm
  obtain ⟨b, hb⟩ := fine.atom_surjective f (i a)
  have : len g a = len f b := by rw [len, ← (hi a).1, ← (hi a).2, ← hb, Finer.addr_atom, Finer.coord_atom]; rfl
  rw [← len_eq_zero, this, len_eq_zero]; exact e.2 j f rfl b (this ▸ l)

theorem spaced_pow (two : 2 ≤ R) (H : Moderate R B) : B.Spaced (R ^ 5) :=
  (spaced_of_moderate (by linarith) H).mono (by rw [pow_add R 2 3]; gcongr; nlinarith [sq_nonneg R])

abbrev crowd (n : ℕ) (R : ℝ) : ℝ := (R ^ 5) ^ n * (2 * (2 * (R ^ 5) ^ 2 + 1) ^ n) * 2 ^ (n + 2)

theorem sum_le_crowd {f : FramedBall n N j} (two : 2 ≤ R) (s : N.size ≤ R) (H : Moderate R f.ball) {g : f.Atom → ℝ} (l : ∀ a, (1 + len f a) ^ (n + 2) * |g a| ≤ K) :
    Summable g ∧ |∑' a, g a| ≤ crowd n R * K := by
  rw [crowd, mul_assoc _ (2 ^ _)]
  refine HodgeSignConclusion.sum_atoms_le (spaced_pow two H) (s.trans (le_self_pow₀ (by linarith) (by simp))) fun a => ?_
  have := len_nonneg f a
  grw [← l a, ← mul_assoc, ← mul_pow, Q_le_gram, ← len_eq]; gcongr
  nlinarith [sq_sqrt this, sq_nonneg (√(len f a) - 1)]

theorem finite_trunc (p : 0 < ℓ) (f : FramedBall n N j) (g : f.Atom → ℝ) : Summable fun a => hat (len f a / ℓ) * g a :=
  summable_of_hasFiniteSupport ((finite_len f (2 * ℓ)).subset fun _ k => (lt_of_hat p (left_ne_zero_of_mul k)).le)

theorem tail_le (E : Estimates c C h) (two : 2 ≤ R) (s : N.size ≤ R) (m : t ∈ c.times N.mod) (H : Moderate R (c.ball N t)) (p : 0 < ℓ) (K0 : 0 ≤ K)
    {F : N.Cell n → Profile n} (l : ∀ a u, ∀ b ≥ 0, ℓ ≤ b + ‖u‖ ^ 2 → (1 + (b + ‖u‖ ^ 2)) ^ (n + 2 * C + 4) * |F a u b (blur c t)| ≤ K) :
    |thetaOf F (c.ball N t) - thetaOf (fun a => trunc ℓ (F a)) (c.ball N t)| ≤ crowd n R * (5 * (R ^ (C + 1)) ^ 2 * K) * (1 + (t / h) ^ 2)⁻¹ := by
  obtain ⟨j, f, e⟩ := (c.ball N t).exists_frame
  have top := E.moderate_le two s m H
  have := E.pos
  rw [← q'_ball c N, ← e] at l; rw [← e] at H ⊢
  obtain ⟨u, v⟩ := sum_le_crowd two s H (K := 5 * (R ^ (C + 1)) ^ 2 * K * (1 + (t / h) ^ 2)⁻¹)
    (g := fun a => (1 - hat (len f a / ℓ)) * F (f.addr a).2 (f.addr a).1 (f.quad (f.coord a)) f.q') fun a => by
    have l0 := len_nonneg f a
    rcases le_or_gt (len f a) ℓ with k | k
    · rw [hat_div_one l0 k]; simp; positivity
    have r : R ≤ R * (1 + len f a) := by nlinarith
    have low := le_of_atom E (two.trans r) (s.trans r) m e (a := a) (by rintro rfl; simp at k; linarith)
      (le_trans (by nlinarith) (le_self_pow₀ (by linarith) two_ne_zero))
    have one : 1 ≤ (R * (1 + len f a)) ^ (C + 1) := one_le_pow₀ (by linarith)
    have : |t / h| ≤ 2 * (R * (1 + len f a)) ^ (C + 1) := abs_le.2 ⟨(le_div_iff₀ this).2 (by linarith), ((div_le_iff₀ this).2 top).trans (by
      linarith [(pow_le_pow_left₀ (by linarith) r C).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right C 1))])⟩
    have : 1 + (t / h) ^ 2 ≤ 5 * ((R * (1 + len f a)) ^ (C + 1)) ^ 2 := by nlinarith [sq_abs (t / h), abs_nonneg (t / h)]
    have l : (1 + len f a) ^ (n + 2 * C + 4) * |F (f.addr a).2 (f.addr a).1 (f.quad (f.coord a)) f.q'| ≤ K := l _ _ _ (f.zero_le_quad _) k.le
    grw [le_mul_inv_iff₀ (by positivity), this, ← l, abs_mul, abs_of_nonneg (sub_nonneg.2 (hat_le _)), ← hat_nonneg, mul_pow]
    generalize 1 + len f a = x; apply le_of_eq; ring
  rw [mul_assoc (crowd n R)]; refine le_of_eq_of_le (congrArg _ (sub_eq_of_eq_add ?_)) v
  exact (tsum_congr fun a => by simp only [AtomicBall.q'_ball, trunc, len]; ring).trans (u.tsum_add (finite_trunc p f fun a => F (f.addr a).2 (f.addr a).1 (f.quad (f.coord a)) f.q'))

theorem integral_le_of_cauchy (p : 0 < h) {g : ℝ → ℝ} (l : ∀ t, |g t| ≤ K * (1 + (t / h) ^ 2)⁻¹) (m : Measurable g) :
    Integrable g ∧ |∫ t, g t| ≤ K * π * h := by
  have i := (integrable_inv_one_add_sq.comp_div p.ne').const_mul K
  refine ⟨i.mono' m.aestronglyMeasurable (.of_forall l), (norm_integral_le_of_norm_le (f := g) i (.of_forall l)).trans_eq ?_⟩
  rw [integral_const_mul, Measure.integral_comp_div fun t => (1 + t ^ 2)⁻¹, integral_univ_inv_one_add_sq, abs_of_pos p, smul_eq_mul]; ring
end Grand.Ample.Inner
