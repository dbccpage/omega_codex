import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.PositiveDefinite

noncomputable section

namespace FormsAsCovers.Infinity.Unit

open MeasureTheory Set Filter Topology Real

variable {n K : ℕ} {p P : Vec n} {φ ψ : Vec n → ℝ} {R : ℝ}

theorem Regular.of_le (h : Regular p K φ) {k : ℕ} (l : k ≤ K) : Regular p k φ := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih h.pred

theorem integrable_exp_abs {c : ℝ} (h : 0 < c) : Integrable fun τ : ℝ => exp (-|τ| / c) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := 0)]
  exact ((integrableOn_exp_mul_Iic (inv_pos.2 h) 0).congr_fun (fun τ l => by simp only [abs_of_nonpos (mem_Iic.1 l)]; congr 1; ring) measurableSet_Iic).union
    ((exp_neg_integrableOn_Ioi 0 (inv_pos.2 h)).congr_fun (fun τ l => by simp only [abs_of_pos (mem_Ioi.1 l)]; congr 1; ring) measurableSet_Ioi)

theorem integral_shift {f : ℝ → ℝ} {c : ℝ} (h : Integrable fun τ => f τ - if τ ≤ 0 then c else 0) (s : ℝ) :
    Integrable (fun τ => f (τ + s) - if τ ≤ 0 then c else 0) ∧
    ∫ τ, (f (τ + s) - if τ ≤ 0 then c else 0) = (∫ τ, (f τ - if τ ≤ 0 then c else 0)) - c * s := by
  have e (τ) : (f (τ + s) - if τ ≤ 0 then c else 0) = (f (τ + s) - if τ + s ≤ 0 then c else 0) +
      ((Ioc 0 (-s)).indicator (fun _ => c) τ - (Ioc (-s) 0).indicator (fun _ => c) τ) := by simp only [indicator, mem_Ioc]; grind
  have i (a b : ℝ) : Integrable ((Ioc a b).indicator fun _ => c) := (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  simp only [e]
  refine ⟨(h.comp_add_right s).add ((i _ _).sub (i _ _)), ?_⟩
  rw [integral_add (h.comp_add_right s) ((i _ _).sub' (i _ _)), integral_sub (i _ _) (i _ _), integral_add_right_eq_self fun τ => f τ - if τ ≤ 0 then c else 0]
  obtain l | l := le_total s 0 <;> simp [l] <;> ring

def sliced (φ : Vec n → ℝ) (v P : Vec n) (τ : ℝ) : ℝ := blur φ v (exp τ • P) - if τ ≤ 0 then φ v else 0

def pole (φ : Vec n → ℝ) (v P : Vec n) : ℝ := ∫ τ, sliced φ v P τ

def weight (a τ : ℝ) : ℝ := exp (-π * (exp (-2 * τ) * a ^ 2))

def newton (φ : Vec n → ℝ) (v P : Vec n) (a : ℝ) : ℝ := ∫ τ, weight a τ * blur φ v (exp τ • P)

theorem measurable_sliced (h : Bump φ) (v P) : Measurable (sliced φ v P) :=
  (continuous_blur h (by fun_prop) (by fun_prop)).measurable.sub (.ite measurableSet_Iic measurable_const measurable_const)

theorem integrable_sliced (h : Bump φ) (v) (ne : P ≠ 0) : Integrable (sliced φ v P) := by
  obtain ⟨C, c, a⟩ := blur_early h
  obtain ⟨D, d, b⟩ := abs_blur_le_div_norm_sq h
  refine ((integrable_exp_abs one_pos).const_mul (C * ‖P‖ + D / ‖P‖ ^ 2)).mono' (measurable_sliced h _ _).aestronglyMeasurable (.of_forall fun τ => ?_)
  rw [sliced, add_mul, div_one]; split_ifs with l
  · refine le_add_of_le_of_nonneg ((a _ _).trans_eq ?_) (by positivity)
    simp [norm_smul, abs_of_nonpos l]; ring
  · have l := not_le.1 l; have := norm_pos_iff.2 ne
    rw [sub_zero]; refine le_add_of_nonneg_of_le (by positivity) ((b _ _ (smul_ne_zero (exp_pos _).ne' ne)).trans ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_exp, abs_of_pos l, exp_neg, ← div_eq_mul_inv, div_div, mul_pow, mul_comm]
    gcongr; exact le_self_pow₀ (one_le_exp l.le) two_ne_zero

theorem blur_exp_smul (φ : Vec n → ℝ) (v P) {c : ℂ} (h : c ≠ 0) (τ) : blur φ v (exp τ • c • P) = blur φ v (exp (τ + log ‖c‖) • P) := by
  rw [smul_comm, blur_smul, smul_smul, exp_add, exp_log (norm_pos_iff.2 h), mul_comm]

theorem pole_smul (h : Bump φ) (v) (ne : P ≠ 0) {c : ℂ} (z : c ≠ 0) : pole φ v (c • P) = pole φ v P - φ v * log ‖c‖ := by
  simp only [pole, sliced, blur_exp_smul _ _ _ z]
  exact (integral_shift (f := fun τ => blur φ v (exp τ • P)) (integrable_sliced h v ne) _).2

theorem pole_comp (φ : Vec n → ℝ) (B : Vec n ≃ₗ[ℂ] Vec n) (v P) : pole (fun v => φ (B v)) v P = pole φ (B v) (B P) := by
  simp only [pole, sliced, blur_comp, ← Complex.coe_smul, map_smul]

theorem pole_shift (φ : Vec n → ℝ) (a v P) : pole (fun v => φ (v + a)) v P = pole φ (v + a) P := by simp only [pole, sliced, blur_shift]

theorem newton_shift (φ : Vec n → ℝ) (a v P r) : newton (fun v => φ (v + a)) v P r = newton φ (v + a) P r := by simp only [newton, blur_shift]

theorem pole_add (h : Bump φ) (k : Bump ψ) (v) (ne : P ≠ 0) : pole (fun v => φ v + ψ v) v P = pole φ v P + pole ψ v P := by
  rw [pole, pole, pole, ← integral_add (integrable_sliced h v ne) (integrable_sliced k v ne)]
  congr 1; ext τ; simp only [sliced, blur_add h k]; split_ifs <;> ring

theorem jet_early (h : Bump φ) (p : Vec n) (hR : 0 < R) : ∃ C ≥ 0, ∀ τ ≤ 0, ∀ v {Y : Type} (u : Y → Vec n × Vec n), (∀ y, ‖(u y).2‖ ≤ R) →
    Jet (fun y => u y - (v, p)) (fun y => blur φ (u y).1 (exp τ • (u y).2) - φ (u y).1) (C * exp (τ / 3)) := by
  obtain ⟨C, c, a⟩ := blur_early h
  obtain ⟨D, d, b⟩ := cubic_blur_smul h
  let B := D + D + C * (R + ‖p‖ + 1)
  have b0 : 0 ≤ B := by positivity
  refine ⟨4 * B, by positivity, fun τ l v Y u hu => ?_⟩
  have cu := (b (exp τ) 1 (exp_pos _).le (exp_le_one_iff.2 l) le_rfl).sub (b 0 1 le_rfl zero_le_one le_rfl)
  simp only [zero_smul, blur_zero, one_pow, mul_one] at cu
  have e1 : exp (τ / 3) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have small (v q) (l : ‖q‖ ≤ R + ‖p‖ + 1) : |blur φ v (exp τ • q) - φ v| ≤ B * exp (τ / 3) ^ 3 := (a _ _).trans (by
    rw [← exp_nat_mul, norm_smul, Real.norm_eq_abs, abs_exp, mul_comm (exp τ), ← mul_assoc]
    gcongr ?_ * exp ?_
    · exact le_add_of_nonneg_of_le (by positivity) (by gcongr)
    · push_cast; linarith)
  rw [mul_assoc]
  refine (cu.mono (D := B) (le_add_of_nonneg_right (by positivity))).jet b0 (v, p) (exp_pos _) e1 (fun w l => small _ _ ?_) (fun y _ => by rw [add_sub_cancel]) fun y l => ?_
  · exact (norm_add_le p w.2).trans (by linarith [norm_snd_le w])
  have := small (u y).1 (u y).2 (by linarith [hu y, norm_nonneg p])
  exact ⟨this.trans (by gcongr _ * ?_; exact pow_le_of_le_one (exp_pos _).le e1 (by simp)), this.trans (by rw [pow_succ', ← mul_assoc]; gcongr)⟩

theorem abs_blur_exp_smul_le (h : Regular p 8 φ) (hR : 0 < R) : ∃ C ≥ 0, ∀ τ v q, R⁻¹ ≤ ‖q‖ →
    |blur φ v (exp τ • q)| ≤ C * exp (-τ) * (exp (-4 * τ) ^ 2 + ‖q - p‖ ^ 8) := by
  obtain ⟨C, c, a⟩ := blur_regular h
  obtain ⟨D, d, b⟩ := abs_blur_le_div_norm_sq h.bump
  refine ⟨√(D * C) * R, by positivity, fun τ v q l => abs_le_of_sq_le_sq ?_ (by positivity)⟩
  have z := (inv_pos.2 hR).trans_le l
  rw [← sq_abs, sq]
  refine (mul_le_mul (b _ _ (smul_ne_zero (exp_pos _).ne' (norm_pos_iff.1 z))) (a v q _ (exp_pos τ)) (abs_nonneg _) (by positivity)).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_exp]
  calc _ ≤ D / (exp τ * R⁻¹) ^ 2 * (C * (exp (-4 * τ) ^ 2 + ‖q - p‖ ^ 8) ^ 2) := by
        gcongr
        refine le_of_eq_of_le ?_ (pow_add_pow_le (by positivity) (by positivity) two_ne_zero)
        simp only [← exp_nat_mul, ← exp_neg]; push_cast; ring_nf
    _ = _ := by simp only [mul_pow, sq_sqrt (mul_nonneg d c), exp_neg]; field_simp

theorem exists_pow_eight (p : Vec n) (R : ℝ) : ∃ A ≥ 1, ∀ q, ‖q‖ ≤ R → ‖q - p‖ ^ 8 ≤ A * ‖q - p‖ ^ 2 :=
  ⟨max 1 ((R + ‖p‖) ^ 6), le_max_left _ _, fun q l => by
    rw [pow_add _ 6 2]; gcongr; exact le_max_of_le_right (by gcongr; exact norm_sub_le_of_le l le_rfl)⟩

theorem jet_blur_exp_smul (h : Regular p 8 φ) (hp : p ≠ 0) (hR : 0 < R) : ∃ C ≥ 0, ∀ τ ≥ 0, ∀ v {Y : Type} (u : Y → Vec n × Vec n), (∀ y, ‖(u y).2‖ ∈ Icc R⁻¹ R) →
    Jet (fun y => u y - (v, p)) (fun y => blur φ (u y).1 (exp τ • (u y).2)) (C * exp (-τ)) := by
  have hp := norm_pos_iff.2 hp
  obtain ⟨k, k0, k1, k2⟩ : ∃ k, 0 < k ∧ k ≤ 1 ∧ k ≤ ‖p‖ / 2 := ⟨_, by positivity, min_le_left 1 (‖p‖ / 2), min_le_right _ _⟩
  obtain ⟨C, c, a⟩ := abs_blur_exp_smul_le h hR
  obtain ⟨C', c', a'⟩ := abs_blur_exp_smul_le h (inv_pos.2 k0)
  obtain ⟨D, d, b⟩ := cubic_blur_smul h.bump
  obtain ⟨A, a1, hA⟩ := exists_pow_eight p R
  obtain ⟨B, b1, b2, b3⟩ := ((eventually_ge_atTop D).and ((eventually_ge_atTop (2 * C' / k ^ 3)).and
    (eventually_ge_atTop (C * ((k ^ 2)⁻¹ + A) * (1 + (R + ‖p‖) ^ 2) / k)))).exists
  have b0 := d.trans b1
  refine ⟨4 * B * k, by positivity, fun τ l v Y u hu => ?_⟩
  have e1 : exp (-4 * τ) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have e4 : exp (-4 * τ) = (exp τ ^ 4)⁻¹ := by simp [← exp_nat_mul, exp_neg]
  have e : B * exp τ ^ 3 * (k * exp (-4 * τ)) = B * k * exp (-τ) := by rw [e4, exp_neg]; field_simp
  refine (((b (exp τ) _ (exp_pos _).le le_rfl (one_le_exp l)).mono (D := B * exp τ ^ 3) (by gcongr)).jet (η := k * exp (-4 * τ)) (by positivity) (v, p) (by positivity)
    (mul_le_one₀ k1 (exp_pos _).le e1) (fun w l => ?_) (fun y _ => by rw [add_sub_cancel]) fun y l => ?_).mono (by rw [e]; linarith)
  · have w1 := (norm_snd_le w).trans (l.trans (mul_le_of_le_one_right k0.le e1))
    have w2 := (norm_snd_le w).trans (l.trans (mul_le_of_le_one_left (exp_pos _).le k1))
    refine (a' τ _ (p + w.2) (by rw [inv_inv]; linarith [norm_le_add_norm_add p w.2])).trans ?_
    rw [add_sub_cancel_left]
    calc _ ≤ C' * exp (-τ) * (exp (-4 * τ) ^ 2 + exp (-4 * τ) ^ 2) := by
          gcongr _ * (_ + ?_); exact (pow_le_pow_left₀ (norm_nonneg _) w2 8).trans (pow_le_pow_of_le_one (exp_pos _).le e1 (by simp))
      _ = 2 * C' / k ^ 3 * exp τ ^ 3 * (k * exp (-4 * τ)) ^ 3 := by rw [e4, exp_neg]; field_simp; ring
      _ ≤ _ := by gcongr
  have key {m : ℝ} (m1 : (k * exp (-4 * τ)) ^ 2 ≤ (1 + (R + ‖p‖) ^ 2) * m) (m2 : ‖(u y).2 - p‖ ^ 2 ≤ (1 + (R + ‖p‖) ^ 2) * m) (m0 : 0 ≤ m) :
      |blur φ (u y).1 (exp τ • (u y).2)| ≤ B * k * exp (-τ) * m := by
    refine (a τ _ _ (hu y).1).trans ?_
    rw [mul_pow, ← le_inv_mul_iff₀ (by positivity)] at m1
    grw [m1, hA _ (hu y).2, m2, ← (div_le_iff₀ k0).1 b3]
    exact le_of_eq (by ring)
  rw [e]
  have o := le_mul_of_one_le_left (sq_nonneg ‖u y - (v, p)‖) (le_add_of_nonneg_right (sq_nonneg (R + ‖p‖)))
  refine ⟨(key ?_ ?_ zero_le_one).trans_eq (mul_one _), key (le_trans (by gcongr) o) (le_trans (by gcongr; exact norm_snd_le (u y - (v, p))) o) (sq_nonneg _)⟩
  · rw [mul_one]; exact le_add_of_le_of_nonneg (pow_le_one₀ (by positivity) (mul_le_one₀ k1 (exp_pos _).le e1)) (sq_nonneg _)
  · rw [mul_one]; exact le_add_of_nonneg_of_le zero_le_one (by gcongr; exact norm_sub_le_of_le (hu y).2 le_rfl)

theorem jet_pole (h : Regular p 8 φ) (hp : p ≠ 0) (hR : 0 < R) : ∃ C, ∀ v {Y : Type} (u : Y → Vec n × Vec n), (∀ y, ‖(u y).2‖ ∈ Icc R⁻¹ R) →
    Jet (fun y => u y - (v, p)) (fun y => pole φ (u y).1 (u y).2) C := by
  obtain ⟨C, c, a⟩ := jet_early h.bump p hR
  obtain ⟨D, d, b⟩ := jet_blur_exp_smul h hp hR
  refine ⟨_, fun v Y u hu => .integral (fun τ => ?_) ((integrable_exp_abs three_pos).const_mul (C + D))
    (fun _ => (measurable_sliced h.bump _ _).aestronglyMeasurable) (lt_max_of_lt_left one_pos) (le_max_right _ _)⟩
  unfold sliced; split_ifs with l
  · exact (a τ l v u fun y => (hu y).2).mono (by rw [abs_of_nonpos l, neg_neg]; gcongr; linarith)
  · have l := (not_le.1 l).le
    simp only [sub_zero]; exact (b τ l v u hu).mono (by rw [abs_of_nonneg l]; gcongr ?_ * exp ?_ <;> linarith)

def loss (x : ℝ) : ℝ := 1 - exp (-π * x ^ 32)

theorem loss_le (x : ℝ) : |loss x| ≤ 20400 * |x| ∧ ‖fderiv ℝ loss x‖ ≤ 20400 * |x| ∧ ‖fderiv ℝ (fderiv ℝ loss) x‖ ≤ 20400 * |x| := by
  have d0 (x : ℝ) := ((hasDerivAt_pow 32 x).const_mul (-π)).exp
  have d1 (x) : HasDerivAt loss (32 * π * (x ^ 31 * exp (-π * x ^ 32))) x := ((d0 x).const_sub 1).congr_deriv (by push_cast; ring)
  have d2 : HasDerivAt (deriv loss) (992 * π * (x ^ 30 * exp (-π * x ^ 32)) - 1024 * π ^ 2 * (x ^ 62 * exp (-π * x ^ 32))) x := by
    rw [funext fun x => (d1 x).deriv]; exact (((hasDerivAt_pow 31 x).mul (d0 x)).const_mul _).congr_deriv (by push_cast; ring)
  have b0 (x : ℝ) {k : ℕ} (l : k ≤ 64) : |x ^ k * exp (-π * x ^ 32)| ≤ 1 := by
    have z : 0 ≤ x ^ 32 := by positivity
    rw [abs_mul, abs_exp, neg_mul, exp_neg, mul_inv_le_iff₀ (exp_pos _), one_mul, abs_pow]
    obtain h | h := le_total |x| 1
    · exact (pow_le_one₀ (abs_nonneg _) h).trans (one_le_exp (by positivity))
    calc _ ≤ |x| ^ 64 := pow_le_pow_right₀ h l
      _ = (x ^ 32) ^ 2 := by rw [Even.pow_abs (by decide)]; ring
      _ ≤ exp (x ^ 32) ^ 2 := by gcongr; linarith [add_one_le_exp (x ^ 32)]
      _ ≤ _ := by rw [← exp_nat_mul]; gcongr; exact_mod_cast two_le_pi
  have b1 {k : ℕ} (l : k ≤ 64) : |x ^ (k + 1) * exp (-π * x ^ 32)| ≤ |x| := by
    rw [pow_succ', mul_assoc, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (b0 x l)
  have m {u v A B : ℝ} (z : 0 ≤ u) (p : u ≤ A) (q : |v| ≤ B) : |u * v| ≤ A * B := by
    rw [abs_mul, abs_of_nonneg z]; exact mul_le_mul p q (abs_nonneg _) (z.trans p)
  have := pi_le_four
  refine ⟨?_, ?_, ?_⟩
  · simpa [show loss 0 = 0 by simp [loss]] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 20400 * 1) (fun x _ => (d1 x).hasDerivWithinAt)
      (fun x _ => m (by positivity) (by linarith) (b0 x (by simp))) (mem_univ 0) (mem_univ x)
  · rw [← norm_deriv_eq_norm_fderiv, (d1 x).deriv]; exact m (by positivity) (by linarith) (b1 (by simp))
  · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ, iteratedDeriv_one, d2.deriv]
    exact (abs_sub _ _).trans ((add_le_add (m (A := 4000) (by positivity) (by linarith) (b1 (by simp)))
      (m (A := 16400) (by positivity) (by nlinarith [pi_pos]) (b1 (by simp)))).trans_eq (by ring))

theorem jet_loss {ε w : ℝ} (h : |w| ≤ ε) {Y : Type} {u : Y → ℝ} (hu : ∀ y, |u y| ≤ ε) (τ : ℝ) :
    Jet (fun y => u y - w) (fun y => loss (exp (-τ / 16) * u y)) (20400 * ε * exp (-τ / 16 + 2 * max 0 (-τ / 16))) := by
  have mem {w : ℝ} (h : |w| ≤ ε) : exp (-τ / 16) * w ∈ Metric.closedBall 0 (exp (-τ / 16) * ε) := by simpa [exp_pos]
  refine ((jet_of_le (f := loss) (C := 20400 * (exp (-τ / 16) * ε)) (convex_closedBall _ _) (fun _ _ => by unfold loss; fun_prop) (fun x l => ?_) (mem h) fun y => mem (hu y)).comp
    (exp (-τ / 16) • .id) (one_le_exp (le_max_left 0 (-τ / 16))) (fun v => ?_) fun y => (mul_sub _ _ _).symm).mono ?_
  · have l : |x| ≤ _ := mem_closedBall_zero_iff.1 l
    obtain ⟨a, b, c⟩ := loss_le x
    exact ⟨by linarith, by linarith, by linarith⟩
  · simp; gcongr; simp
  · rw [exp_add, two_mul, exp_add]; linarith

def rest (φ : Vec n → ℝ) (v P : Vec n) (w : ℝ) : ℝ := ∫ τ, loss (exp (-τ / 16) * w) * (blur φ v (exp τ • P) - φ v)

theorem jet_bump (h : Bump φ) (p : Vec n) : ∃ C ≥ 0, ∀ v {Y : Type} (u : Y → Vec n × Vec n), Jet (fun y => u y - (v, p)) (fun y => φ (u y).1) C := by
  choose D hD using h.exists_deriv_le
  have z (k) : 0 ≤ D k := (norm_nonneg _).trans (hD k 0)
  refine ⟨(D 0 + D 1 + D 2) * 1 ^ 2, by linarith [z 0, z 1, z 2], fun v Y u => ?_⟩
  refine (jet_of_le convex_univ (fun _ _ => h.1.contDiffAt.of_le (by norm_cast)) (fun x _ => ?_) (mem_univ v) fun y => mem_univ (u y).1).comp
    (.fst ℝ _ _) le_rfl (fun v => by simpa using norm_fst_le v) fun _ => rfl
  have a := hD 0 x; have b := hD 1 x; have c := hD 2 x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at a; rw [norm_iteratedFDeriv_one] at b; rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at c
  refine ⟨?_, ?_, ?_⟩ <;> linarith [z 0, z 1, z 2]

theorem jet_rest (h : Regular p 8 φ) (hp : p ≠ 0) (hR : 0 < R) : ∃ C > 0, ∀ ε > 0, ∀ v w {Y : Type} (u : Y → Vec n × Vec n) (w' : Y → ℝ),
    (∀ y, ‖(u y).2‖ ∈ Icc R⁻¹ R) → |w| ≤ ε → (∀ y, |w' y| ≤ ε) → Jet (fun y => (u y - (v, p), w' y - w)) (fun y => rest φ (u y).1 (u y).2 (w' y)) (ε * C) := by
  obtain ⟨C, c, a⟩ := jet_early h.bump p hR
  obtain ⟨D, d, b⟩ := jet_blur_exp_smul h hp hR
  obtain ⟨E, e, f⟩ := jet_bump h.bump p
  have int := (integrable_exp_abs (c := 16) (by norm_num)).const_mul (6 * 20400 * (C + D + E))
  refine ⟨max 1 (∫ τ : ℝ, 6 * 20400 * (C + D + E) * exp (-|τ| / 16)), by simp, fun ε ε0 v w Y u w' hu hw hw' => .integral (fun τ => ?_) (int.const_mul ε)
    (fun _ => (Continuous.mul (by unfold loss; fun_prop) ((continuous_blur h.bump (by fun_prop) (by fun_prop)).sub continuous_const)).aestronglyMeasurable)
    (by positivity) (by rw [integral_const_mul]; gcongr; simp)⟩
  have : Jet (fun y => u y - (v, p)) (fun y => blur φ (u y).1 (exp τ • (u y).2) - φ (u y).1) ((C + D + E) * exp (min τ 0 / 3)) := by
    obtain l | l := le_total τ 0
    · exact (a τ l v u fun y => (hu y).2).mono (by rw [min_eq_left l]; gcongr; linarith)
    · exact ((b τ l v u hu).sub (f v u)).mono (by simp [l]; nlinarith [exp_le_one_iff.2 (neg_nonpos.2 l)])
  refine (((jet_loss hw hw' τ).comp (.snd ℝ _ _) le_rfl (fun v => by simpa using norm_snd_le v) fun _ => rfl).mul
    (this.comp (.fst ℝ _ _) le_rfl (fun v => by simpa using norm_fst_le v) fun _ => rfl)).mono ?_
  calc _ = ε * (6 * 20400 * (C + D + E) * (exp (-τ / 16 + 2 * max 0 (-τ / 16)) * exp (min τ 0 / 3))) := by ring
    _ ≤ _ := by rw [← exp_add]; gcongr; clear * -; grind

def euler₀ : ℝ := ∫ τ, (loss (exp (-τ / 16)) - if τ ≤ 0 then 1 else 0)

theorem loss_eq {a : ℝ} (h : 0 < a) (τ) : loss (exp (-τ / 16) * exp (log a / 16)) = 1 - weight a τ := by
  conv_rhs => rw [← exp_log h]
  simp only [loss, weight, ← exp_nat_mul, ← exp_add]; push_cast; ring_nf

theorem newton_eq (h : Bump φ) (v) (ne : P ≠ 0) {a : ℝ} (ha : 0 < a) : Integrable (fun τ => weight a τ * blur φ v (exp τ • P)) ∧
    newton φ v P a = pole φ v P - φ v * (euler₀ + log a) - rest φ v P (exp (log a / 16)) := by
  have i0 : Integrable fun τ => loss (exp (-τ / 16)) - if τ ≤ 0 then 1 else 0 := by
    refine ((integrable_exp_abs (c := 16) (by norm_num)).const_mul 20400).mono'
      (Measurable.sub (by unfold loss; fun_prop) (.ite measurableSet_Iic measurable_const measurable_const)).aestronglyMeasurable (.of_forall fun τ => ?_)
    split_ifs with l
    · rw [loss, sub_sub_cancel_left, norm_neg, Real.norm_eq_abs, abs_exp, abs_of_nonpos l, ← exp_nat_mul]
      refine le_trans (exp_le_exp.2 ?_) (le_mul_of_one_le_left (exp_pos _).le (by norm_num))
      push_cast; nlinarith [add_one_le_exp (32 * (-τ / 16)), two_le_pi]
    · simpa [abs_of_pos (not_le.1 l)] using (loss_le (exp (-τ / 16))).1
  obtain ⟨i1, e1⟩ := integral_shift (f := fun τ => loss (exp (-τ / 16))) i0 (-log a)
  have e (τ) : loss (exp (-(τ + -log a) / 16)) = 1 - weight a τ := by rw [← loss_eq ha, ← exp_add]; ring_nf
  simp only [e] at i1 e1
  have i2 := integrable_sliced h v ne
  have w0 (τ) : 0 < weight a τ := exp_pos _
  have w1 (τ) : weight a τ ≤ 1 := exp_le_one_iff.2 (by rw [neg_mul, neg_nonpos]; positivity)
  have i3 : Integrable fun τ => weight a τ * blur φ v (exp τ • P) := by
    refine (i2.abs.add (i1.abs.mul_const |φ v|)).mono' (Continuous.mul (by unfold weight; fun_prop) (continuous_blur h (by fun_prop) (by fun_prop))).aestronglyMeasurable (.of_forall fun τ => ?_)
    simp only [Pi.add_apply, sliced, Real.norm_eq_abs, abs_mul, abs_of_pos (w0 τ)]
    split_ifs
    · rw [sub_sub_cancel_left, abs_neg, abs_of_pos (w0 τ)]
      nlinarith [w0 τ, w1 τ, abs_sub_abs_le_abs_sub (blur φ v (exp τ • P)) (φ v), abs_nonneg (blur φ v (exp τ • P) - φ v)]
    · rw [sub_zero]; exact le_add_of_le_of_nonneg (mul_le_of_le_one_left (abs_nonneg _) (w1 τ)) (by positivity)
  refine ⟨i3, ?_⟩
  have : rest φ v P (exp (log a / 16)) = ∫ τ, sliced φ v P τ - φ v * (1 - weight a τ - if τ ≤ 0 then 1 else 0) - weight a τ * blur φ v (exp τ • P) := by
    rw [rest]; congr 1; ext τ; rw [loss_eq ha, sliced]; split_ifs <;> ring
  rw [this, integral_sub (i2.sub' (i1.const_mul _)) i3, integral_sub i2 (i1.const_mul _), integral_const_mul, e1, pole, newton, euler₀]; ring

end FormsAsCovers.Infinity.Unit
