import Gln.GaussianModel.AllRanks.EntryTimes.TimeBounds
import Gln.GaussianModel.AllRanks.EntryTimes.SmoothedBalls.SingleAtom

noncomputable section

namespace Grand.Entry

open MeasureTheory 𝔸 Set Real Filter
open BallForms (gauss)
open scoped SchwartzMap

variable {n : ℕ} {c : Chain n} {N : Window} {τ r R : ℝ} {φ : Test (Fin n) ℝ}

namespace Atoms

variable (A : Atoms c N) {a a' : A}

instance : Countable A := by
  refine countable_univ_iff.1 ((countable_iUnion fun p : {t : ℚ // ↑t ∈ c.times N.mod} × ℕ => (A.finite_early p.1.2 p.2).countable).mono fun a _ => ?_)
  obtain ⟨t, l, ht⟩ := ((c.isOpen_times _).eventually_mem (A.time_mem a)).exists_gt
  obtain ⟨q, l, l'⟩ := exists_rat_btwn l
  exact mem_iUnion.2 ⟨(⟨q, c.isLowerSet_times _ l'.le ht⟩, _), fun _ => l.le, Nat.le_ceil _⟩

theorem exists_vector (τ) : ∃ j ≤ n, ∃ p : A →+ WithLp 2 (Euc (Fin j) × Euc (Fin n)), ∀ a, ‖p a‖ = A.length τ a := by
  obtain ⟨j, l, ρ, h⟩ : ∃ j ≤ n, ∃ ρ : A →+ Euc (Fin j), ∀ a, A.quad τ a = ‖ρ a‖ ^ 2 := by
    obtain s | p := z_cases c
    · exact ⟨n, le_rfl, 0, by simp [quad, s]⟩
    obtain ⟨j, l, ρ, h⟩ := A.exists_root p
    refine ⟨j, l, exp (-τ / c.z) • ρ, fun a => ?_⟩
    obtain rfl | ne := eq_or_ne a 0
    · simp [quad]
    rw [A.quad_eq p ne, AddMonoidHom.smul_apply, norm_smul, h a ne, norm_of_nonneg (exp_nonneg _), ← exp_add]
    ring_nf
  exact ⟨j, l, (WithLp.addEquiv 2 _).symm.toAddMonoidHom.comp (ρ.prod ((AddMonoidHom.fst ..).comp A.addr)), fun a => by
    simp [WithLp.prod_norm_eq_of_L2, length, h]⟩

theorem length_nonneg (τ) (a : A) : 0 ≤ A.length τ a := sqrt_nonneg _

theorem length_le {y : ℝ} (hy : 0 ≤ y) (h : A.quad τ a ≤ y ^ 2) : A.length τ a ≤ y + ‖(A.addr a).1‖ :=
  sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg (A.addr a).1]⟩

theorem quad_le_one (h : a ≠ 0 → A.time a ≤ τ) : A.quad τ a ≤ 1 := by
  unfold quad
  split_ifs with z
  exacts [zero_le_one, exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [h (not_or.1 z).2]) c.z_nonneg)]

variable {A} in
theorem Present.sub (h : A.Present τ a) (h' : A.Present τ a') : A.Present τ (a - a') := fun s ne => by
  simpa [s] using A.time_sub_le (h s) (h' s) (sub_ne_zero.1 ne)

theorem sum_length_le (NR : N.size ≤ R) (hτ : τ ∈ c.times N.mod) (m : Moderate R (c.ball N τ)) {s : Finset A} (pr : ∀ a ∈ s, A.Present τ a) :
    ∑ a ∈ s, ((1 + A.length τ a) ^ (n + n + 2))⁻¹ ≤ R ^ n * (2 * (2 * R + 1) ^ (n + n)) := by
  classical
  obtain ⟨j, l, p, h⟩ := A.exists_vector τ
  have hR : 0 < R := lt_of_lt_of_le (by simp [NeZero.pos]) NR
  rw [← Finset.sum_fiberwise s fun a => (A.addr a).2]
  refine (Finset.sum_le_card_nsmul _ _ (2 * (2 * R + 1) ^ (n + n)) fun y _ => ?_).trans (by simp; gcongr)
  simpa [h] using sum_le_of_apart (s := {a ∈ s | (A.addr a).2 = y}) (p := p) (d := n + n) 0 (by simp [(WithLp.linearEquiv 2 ℝ (_ × _)).finrank_eq, l])
    (inv_pos.2 hR) fun a ha a' ha' ne => by
      rw [Finset.coe_filter] at ha ha'
      simpa only [← map_sub, h] using m.le_length A hτ ((pr a ha.1).sub (pr a' ha'.1)) (sub_ne_zero.2 ne) (by simp [ha.2, ha'.2])

theorem age_nonneg (τ) (a : A) : 0 ≤ A.age τ a := by unfold age; positivity

theorem of_age_ne (h : A.age τ a ≠ 0) : a ≠ 0 ∧ A.time a ≤ τ ∧ A.age τ a = τ - A.time a := by grind [age]

end Atoms

variable (n) in
theorem eventually_sum_age_le (k : ℕ) : ∀ᶠ C : ℕ in atTop, ∀ {c : Chain n} {N : Window} (A : Atoms c N) {h R τ : ℝ}, Gauged c k h → 2 ≤ R → N.size ≤ R →
    τ ∈ c.times N.mod → Moderate R (c.ball N τ) → ∀ s : Finset A, ∑ a ∈ s, A.age τ a / (1 + ‖(A.addr a).1‖) ^ C ≤ R ^ C * h := by
  classical
  obtain ⟨K, H₁, H₂⟩ := ((eventually_early n k).and (eventually_moderate_le n k)).exists
  filter_upwards [eventually_le_pow fun R => 2 * R ^ K * 2 ^ (n + n + 2) * (R ^ n * (2 * (2 * R + 1) ^ (n + n))), eventually_ge_atTop (K + (n + n + 2))]
    with C H le c N A h R τ g hR NR hτ m s
  have := g.pos
  rw [← Finset.sum_filter_of_ne (p := (A.age τ · ≠ 0)) (by simp +contextual)]
  grw [← H R hR, ← A.sum_length_le NR hτ m (s := {a ∈ s | A.age τ a ≠ 0}) fun a h _ _ => (A.of_age_ne (Finset.mem_filter.1 h).2).2.1,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  obtain ⟨ne, l, e⟩ := A.of_age_ne (Finset.mem_filter.1 ha).2
  have len := A.length_le (τ := τ) (a := a) zero_le_one (by simpa using A.quad_le_one fun _ => l)
  have X1 : 1 ≤ 1 + ‖(A.addr a).1‖ := by simp
  have l₁ := (H₁ A (R := R * (1 + ‖(A.addr a).1‖)) g (by nlinarith) (by nlinarith)).2 a ne (by nlinarith)
  generalize 1 + ‖(A.addr a).1‖ = X at len X1 l₁
  have l₂ : τ ≤ (R * X) ^ K * h := by grw [← X1, mul_one, H₂ g hR NR hτ m]
  have := A.length_nonneg τ a
  grw [show A.age τ a ≤ 2 * (R * X) ^ K * h by linarith, show 1 + A.length τ a ≤ 2 * X by linarith, ← pow_le_pow_right₀ X1 le, pow_add X K]
  exact le_of_eq (by simp only [mul_pow]; field_simp)

variable (n) in
theorem exists_mean_add_sub_le (D : ℕ) : ∃ C > 0, ∀ {q : Matrix (Fin n) (Fin n) ℝ} {R : ℝ} (f : 𝓢(Euc (Fin n), ℝ)) (x), q.PosSemidef → 1 ≤ R →
    √q.trace ≤ R → |∫ v, f (x + v) ∂gauss q - f x| ≤ Schwartz.size (D + 1) f / (1 + ‖x‖) ^ (D + 1) * (C * R ^ (D + 1) * √q.trace) := by
  obtain ⟨C₁, h₁, H₁⟩ := exists_moment n 1
  obtain ⟨C₂, h₂, H₂⟩ := exists_moment n (D + 1 + 1)
  refine ⟨2 ^ D * (C₁ + C₂), by positivity, fun {q R} f x h hR sp => ?_⟩
  have := Schwartz.size_nonneg (D + 1) f
  have le (v) : ‖f (x + v) - f x‖ ≤ Schwartz.size (D + 1) f / (1 + ‖x‖) ^ (D + 1) * (2 ^ D * (‖v‖ ^ 1 + ‖v‖ ^ (D + 1 + 1))) := by
    refine ((convex_closedBall x ‖v‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (C := Schwartz.size (D + 1) f / (1 + ‖x‖) ^ (D + 1) * (1 + ‖v‖) ^ (D + 1)) (fun _ _ => f.differentiableAt) (fun u m => ?_) (by simp) (by simp)).trans ?_
    · have : 1 + ‖x‖ ≤ (1 + ‖v‖) * (1 + ‖u‖) := by nlinarith [mem_closedBall_iff_norm.1 m, norm_le_insert u x, norm_nonneg u, norm_nonneg v]
      grw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), this, mul_pow, ← Schwartz.le_size f (j := 1) (by simp) u, norm_iteratedFDeriv_one]
      linarith
    · grw [add_pow_le zero_le_one (norm_nonneg v), add_sub_cancel_left, Nat.add_sub_cancel]
      exact le_of_eq (by ring)
  have := norm_integral_le_of_norm_le ((((integrable_norm_pow q _).fun_add (integrable_norm_pow q _)).const_mul _).const_mul _) (.of_forall le)
  rw [integral_sub (integrable_gauss _ (by fun_prop) q) (integrable_const _), integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_const_mul, integral_add (integrable_norm_pow ..) (integrable_norm_pow ..)] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  grw [H₁ h, H₂ h, pow_succ _ (D + 1), pow_le_pow_left₀ (sqrt_nonneg _) sp (D + 1), le_mul_of_one_le_right (a := _ ^ 1) (by positivity) (one_le_pow₀ (n := D + 1) hR)]
  linarith

theorem exists_bell_le_pow (D : ℕ) : ∃ C > 0, ∀ y ≥ 0, exp (-π * y ^ 2) ≤ C / (1 + y) ^ D := by
  refine ⟨D.factorial * exp 2, by positivity, fun y hy => ?_⟩
  have := pow_div_factorial_le_exp (1 + y) (by positivity) D
  rw [div_le_iff₀' (by positivity)] at this
  grw [le_div_iff₀ (by positivity), this, mul_left_comm, ← exp_add]
  gcongr
  nlinarith [pi_gt_three, sq_nonneg (y - 1), sq_nonneg y]

open Classical in
def Atoms.jump (A : Atoms c N) (r : ℝ) (a : A) : ℝ := if a ≠ 0 → A.time a ≤ r then 1 else 0

variable (n) in
theorem exists_weight_le (D : ℕ) : ∃ C > 0, ∀ {c : Chain n} {N : Window} {A : Atoms c N} (L : A.Lift) {r τ} (a), r ≤ τ →
    exp (-π * L.size r (L.emb a) ^ 2) ≤ C / (1 + L.size τ (L.emb a)) ^ D ∧
    |exp (-π * L.size r (L.emb a) ^ 2) - A.jump r a| ≤ C / (1 + L.size τ (L.emb a)) ^ D * exp (-|r - A.time a| / c.z) := by
  obtain ⟨C, hC, H⟩ := exists_bell_le_pow (D + 1)
  refine ⟨max C (π * (1 + 1) ^ D), by positivity, fun {c N A} L r τ a l => ?_⟩
  have p := L.z_pos
  have y0 := L.size_nonneg τ (L.emb a)
  have Y0 := L.size_nonneg r (L.emb a)
  have le : L.size τ (L.emb a) ≤ L.size r (L.emb a) := by unfold Blurred.size; gcongr
  refine ⟨by grw [H _ Y0, le, ← le_max_left, ← pow_le_pow_right₀ (by simpa) D.le_succ], ?_⟩
  obtain rfl | ne := eq_or_ne a 0
  · simp [Atoms.jump]; positivity
  obtain h | h := le_or_gt (A.time a) r
  · have s0 : 0 ≤ (r - A.time a) / c.z := div_nonneg (sub_nonneg.2 h) p.le
    grw [le, Atoms.jump, ite_eq_left fun _ => h, abs_sub_comm, peak_of_ge h, L.size_emb ne, ← neg_sub r, neg_div, ← lack, abs_of_nonneg (lack_nonneg _),
      lack_le s0, ← le_max_right]
    gcongr
    grw [le_div_iff₀ (by positivity), ← s0, neg_zero, exp_zero]
  · grw [le, Atoms.jump, ite_eq_right (by simpa [ne]), sub_zero, abs_exp, H _ Y0, ← le_max_left, pow_succ, ← div_div, div_eq_mul_inv (_ / _)]
    gcongr
    grw [peak_of_le h.le, L.size_emb ne, ← neg_sub _ r, neg_div, exp_neg, ← le_add_of_nonneg_left zero_le_one]

variable (n) in
theorem exists_terms : ∃ C > 0, ∀ {c : Chain n} {N : Window} (A : Atoms c N) {R τ : ℝ} {φ : Test (Fin n) ℝ}, 0 < c.z → 1 ≤ R → spread c τ ≤ R → N.Fits φ →
    ∃ m : A → ℝ → ℝ, (∀ a, Continuous (m a)) ∧ (∀ r, HasSum (m · r) (c.mass 1 r φ)) ∧ ∀ a, ∀ r ≤ τ, |m a r - φ (N.point (A.addr a)) * A.jump r a| ≤
      C * R ^ (n + n + 3) * φ.seminorm (n + n + 2) * ((1 + A.length τ a) ^ (n + n + 2))⁻¹ * (exp (-|r - τ| / c.z) + exp (-|r - A.time a| / c.z)) := by
  obtain ⟨C₁, h₁, H₁⟩ := exists_mean_add_sub_le n (n + n + 1)
  obtain ⟨C₂, h₂, H₂⟩ := exists_weight_le n (n + n + 2)
  refine ⟨C₂ * max C₁ 1, by positivity, fun {c N} A R τ φ p hR sp fits => ?_⟩
  obtain ⟨L⟩ := A.nonempty_lift p
  have inj : Function.Injective L.emb := (injective_iff_map_eq_zero _).2 fun a z => by_contra fun ne => by simpa [z] using (L.norm_root ne).symm
  refine ⟨fun a r => L.share r φ (L.emb a), fun a => ?_, fun r => (inj.hasSum_iff fun t out => ?_).2 (L.hasSum r φ), fun a r l => ?_⟩
  · refine .mul (by unfold Blurred.size; fun_prop) (Continuous.congr ?_ fun r => (integral_blur (by fun_prop) r 0).symm)
    exact continuous_of_dominated (fun _ => Continuous.aestronglyMeasurable (by fun_prop)) (fun _ => .of_forall fun _ => φ.norm_le_seminorm 0 _)
      (integrable_const _) (.of_forall fun _ => by fun_prop)
  · exact mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun v => by_contra fun z => out (L.surj (by simpa using fits.support z))))
  obtain ⟨w₁, w₂⟩ := H₂ L a l
  have y0 := L.size_nonneg τ (L.emb a)
  have := φ.seminorm_nonneg (n + n + 2)
  have := A.length_nonneg τ a
  have := spread_nonneg c r
  have len : 1 + A.length τ a ≤ (1 + L.size τ (L.emb a)) * (1 + ‖(A.addr a).1‖) := by
    have := A.length_le (τ := τ) (a := a) y0 (by obtain rfl | ne := eq_or_ne a 0; exacts [by simp [Atoms.quad], by rw [A.quad_eq p ne, L.size_emb ne]])
    nlinarith only [this, y0, norm_nonneg (A.addr a).1]
  have e : smear c r φ (L.atom (L.emb a)) = ∫ v, φ.slice (N.lift (A.addr a).2) ((A.addr a).1 + v) ∂gauss (blur c r) :=
    integral_congr_ae (.of_forall fun v => fits.periodic (by simp [L.real_eq]) (by simpa [Window.InCell] using L.inCell a))
  have e₁ : |smear c r φ (L.atom (L.emb a)) - φ (N.point (A.addr a))| ≤
      φ.seminorm (n + n + 2) / (1 + ‖(A.addr a).1‖) ^ (n + n + 2) * (max C₁ 1 * R ^ (n + n + 2) * (exp ((r - τ) / c.z) * R)) := by
    refine e ▸ (H₁ _ _ (blur_nonneg c r) hR ((spread_mono c l).trans sp)).trans ?_
    grw [φ.size_le_seminorm, ← spread, spread_eq c r τ, sp, ← le_max_left]
  have e₂ : |φ (N.point (A.addr a))| ≤ φ.seminorm (n + n + 2) / (1 + ‖(A.addr a).1‖) ^ (n + n + 2) * (max C₁ 1 * R ^ (n + n + 3)) := by
    grw [← le_max_right, ← hR, one_pow, mul_one, mul_one, le_div_iff₀' (by positivity)]
    exact φ.le_seminorm _ (N.point (A.addr a))
  have split (E S F J : ℝ) : E * S - F * J = E * (S - F) + (E - J) * F := by ring
  dsimp only
  grw [Blurred.share, split, abs_add_le, abs_mul, abs_mul, abs_exp, e₁, e₂, w₂, w₁, len, peak_of_le l, mul_pow, mul_inv]
  exact le_of_eq (by simp only [div_eq_mul_inv]; ring)

theorem Atoms.hasTotal_jump (A : Atoms c N) (τ) (a : A) [Decidable (a = 0)] :
    HasTotal ((Iic τ).indicator fun r => A.jump r a - if a = 0 then 1 else 0) 0 (A.age τ a) := by
  obtain rfl | ne := eq_or_ne a 0
  · simpa [jump, age] using hasTotal_integral (g := fun _ => 0) (by simp)
  exact (hasTotal_integral ((integrable_indicator_iff (measurableSet_Icc (a := A.time a) (b := τ))).2 (integrableOn_const (C := (1 : ℝ)) (by simp)))).congr
    (fun t => by simp only [indicator, mem_Icc, mem_Iic, jump]; grind) rfl (by simp [age, ne])

theorem Atoms.hasSum_of_sharp (A : Atoms c N) (s : c.z = 0) (hr : r ∈ c.times N.mod) (fits : N.Fits φ) :
    HasSum (fun a => φ (N.point (A.addr a)) * A.jump r a) (c.mass N.mod r φ) := by
  classical
  refine (((A.injective s).hasSum_iff fun x out => ?_).2
    ((hasSum_subtype_iff_indicator (f := fun x => φ (N.point x)) (s := c.atoms N r)).1 (c.hasSum_mass N s hr fits))).congr_fun fun a => ?_
  · exact indicator_of_notMem (fun m => out (((A.sharp s r hr x).1 m).imp fun _ h => h.1)) _
  · simp [jump, indicator, A.addr_mem_atoms s]

variable (n) in
theorem exists_before_sub_le : ∃ C > 0, ∀ {c : Chain n} {N : Window} (A : Atoms c N) {R τ : ℝ} {φ : Test (Fin n) ℝ}, 1 ≤ R → N.size ≤ R →
    τ ∈ c.times N.mod → Moderate R (c.ball N τ) → N.Fits φ → (Summable fun a => |φ (N.point (A.addr a))| * A.age τ a) →
    |c.before N.mod τ φ - φ 0 * τ - ∑' a, φ (N.point (A.addr a)) * A.age τ a| ≤
      C * R ^ (n + n + 3) * (R ^ n * (2 * (2 * R + 1) ^ (n + n))) * (φ.seminorm (n + n + 2) * c.z) := by
  classical
  obtain ⟨C, hC, H⟩ := exists_terms n
  refine ⟨4 * C, by positivity, fun {c N} A R τ φ hR NR hτ mod fits sum => ?_⟩
  obtain ⟨e, int, all, le⟩ : ∃ e : A → ℝ → ℝ, (∀ a, IntegrableOn (e a) (Iic τ)) ∧
      (∀ r ≤ τ, HasSum (fun a => φ (N.point (A.addr a)) * A.jump r a + e a r) (c.mass N.mod r φ)) ∧ ∀ s : Finset A, ∑ a ∈ s, ∫ r in Iic τ, ‖e a r‖ ≤
        4 * C * R ^ (n + n + 3) * (R ^ n * (2 * (2 * R + 1) ^ (n + n))) * (φ.seminorm (n + n + 2) * c.z) := by
    obtain s | p := z_cases c
    · exact ⟨fun _ _ => 0, by simp, fun r l => by simpa using A.hasSum_of_sharp s (c.isLowerSet_times _ l hτ) fits, by simp [s]⟩
    obtain ⟨m, cont, all, le⟩ := H A p hR ((A.moderate_iff hτ).1 mod).1 fits
    have := φ.seminorm_nonneg (n + n + 2)
    have T (a) := ((hasTotal_peak p τ).add (hasTotal_peak p (A.time a))).mul (C * R ^ (n + n + 3) * φ.seminorm (n + n + 2) * ((1 + A.length τ a) ^ (n + n + 2))⁻¹)
    have T₁ (a) := (T a).1
    have T₂ (a) := (T a).2
    simp only [add_zero, mul_zero, zero_mul, sub_zero] at T₁ T₂
    have jump (a) : Measurable (A.jump · a) := Monotone.measurable fun r r' l => by grind [Atoms.jump]
    have ae (a) := ae_restrict_of_forall_mem (μ := volume) measurableSet_Iic (le a)
    refine ⟨fun a r => m a r - φ (N.point (A.addr a)) * A.jump r a, fun a => (T₁ a).integrableOn.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae a),
      fun r _ => by simpa [mass_of_pos p N.mod] using all r, fun s => ?_⟩
    grw [← A.sum_length_le NR hτ mod (s := s) fun _ _ s => (p.ne' s).elim, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (T₁ a).integrableOn (ae a)).trans ?_
    have := A.length_nonneg τ a
    grw [setIntegral_le_integral (T₁ a) (.of_forall fun _ => by positivity), T₂]
    linarith
  have J₁ (a) := (A.hasTotal_jump τ a).1
  have J₂ (a) := (A.hasTotal_jump τ a).2
  simp only [zero_mul, sub_zero, integrable_indicator_iff measurableSet_Iic, integral_indicator measurableSet_Iic] at J₁ J₂
  have se := summable_of_sum_le (fun a => integral_nonneg fun _ => norm_nonneg _) le
  have S := hasSum_integral_of_summable_integral_norm (fun a => ((J₁ a).const_mul (φ (N.point (A.addr a)))).fun_add (int a)) <|
    (sum.add se).of_nonneg_of_le (fun a => integral_nonneg fun _ => norm_nonneg _) fun a => by
      rw [← J₂, ← integral_const_mul, ← integral_add ((J₁ a).const_mul _) (int a).norm]
      refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (((J₁ a).const_mul _).add (int a).norm) (.of_forall fun r => ?_)
      exact (norm_add_le ..).trans_eq (by rw [norm_mul, norm_eq_abs, norm_of_nonneg (by grind [Atoms.jump])])
  rw [setIntegral_congr_fun (g := fun r => c.mass N.mod r φ - φ 0) measurableSet_Iic fun r l =>
    (((all r l).sub (hasSum_ite_eq 0 (φ 0))).congr_fun fun a => by split_ifs with z <;> simp [z, mul_sub, sub_add_eq_add_sub]).tsum_eq] at S
  have sφ : Summable fun a => φ (N.point (A.addr a)) * A.age τ a := sum.of_norm_bounded fun a => by simp [abs_of_nonneg (A.age_nonneg τ a)]
  rw [Chain.before, add_sub_cancel_left]
  refine ((S.sub sφ.hasSum).norm_le_of_bounded se.hasSum fun a => ?_).trans (se.tsum_le_of_sum_le le)
  rw [integral_add ((J₁ a).const_mul _) (int a), integral_const_mul, J₂, add_sub_cancel_left]
  exact norm_integral_le_integral_norm _

end Grand.Entry
