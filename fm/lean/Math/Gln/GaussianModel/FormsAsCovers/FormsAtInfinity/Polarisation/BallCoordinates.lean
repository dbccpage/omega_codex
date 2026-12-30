import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.DerivativeBounds
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.SpectrumVanishing
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.PositiveDefinite
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open MeasureTheory Set Filter Real FormsAsCovers.Infinity.Unit Matrix
open scoped ContDiff

variable {n : ℕ}

abbrev Par (n : ℕ) := Vec n × Point n

def side (y : Par n) (t : Vec n) (η : ℂ) : Vec n := fun i => y.2.1 i ⬝ᵥ t + η * y.2.2.1 i

def outer (l : ℝ) (y : Par n) (t : Vec n) (η : ℂ) : ℂ × ℂ := (y.2.2.2 ⬝ᵥ t, y.1 ⬝ᵥ t - η / l)

def term (ψ : Vec n → ℝ) (l τ : ℝ) (t : Vec n) (y : Par n) : ℝ :=
  gauss (exp (-τ) • (y.2.2.2 ⬝ᵥ t)) * blur ψ (side y t (l * y.1 ⬝ᵥ t)) ((exp τ * l) • y.2.2.1)

def kernel (ψ : Vec n → ℝ) (w : (ℂ × ℂ) × Vec n) : ℝ := gauss w.1.1 * gauss w.1.2 * ψ w.2

variable {ψ : Vec n → ℝ} {l τ R c ρ : ℝ} {t : Vec n} {y : Par n} {U : Set (Par n)}

theorem term_eq (p : 0 < l) : term ψ l τ t y = (exp (-τ) / l) ^ 2 * ∫ η, kernel ψ (exp (-τ) • outer l y t η, side y t η) := by
  have z : (l : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have := Measure.integral_comp_smul_of_nonneg volume (fun η : ℂ => kernel ψ (exp (-τ) • outer l y t (l * y.1 ⬝ᵥ t + η), side y t (l * y.1 ⬝ᵥ t + η)))
    (exp τ * l) (hR := by positivity)
  rw [integral_add_left_eq_self (fun η => kernel ψ (exp (-τ) • outer l y t η, side y t η)), Complex.finrank_real_complex] at this
  rw [show (exp (-τ) / l) ^ 2 = ((exp τ * l) ^ 2)⁻¹ by rw [exp_neg]; field_simp, ← smul_eq_mul, ← this, term, blur_eq, ← integral_const_mul]
  congr 1; ext ζ
  simp only [kernel, outer, Prod.smul_mk, mul_assoc]
  congr 2
  · rw [show gauss ζ = gauss (-ζ) by simp [gauss]]; congr 1
    simp [exp_neg]; field_simp; ring
  · congr 1; ext i; simp [side]; ring

theorem norm_dot_le (a t : Vec n) : ‖a ⬝ᵥ t‖ ≤ n * (‖a‖ * ‖t‖) :=
  (norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (norm_le_pi_norm a i) (norm_le_pi_norm t i)).trans (by simp)

theorem norm_deriv_comp_le {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Y → ℝ}
    (s : ContDiff ℝ ∞ f) (A : X →L[ℝ] Y) (h : ‖A‖ ≤ 1) (j : ℕ) (x) : ‖iteratedFDeriv ℝ j (f ∘ A) x‖ ≤ ‖iteratedFDeriv ℝ j f (A x)‖ := by
  rw [A.iteratedFDeriv_comp_right s x (by simp)]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) (by simpa using pow_le_one₀ (norm_nonneg A) h))

@[fun_prop] theorem contDiff_gauss : ContDiff ℝ ∞ gauss := (contDiff_const.mul (contDiff_norm_sq ℝ)).exp

theorem exists_gauss_le (N : ℕ) : ∃ C, ∀ j ≤ 3, ∀ w : ℂ × ℂ,
    ‖iteratedFDeriv ℝ j (fun w : ℂ × ℂ => gauss w.1 * gauss w.2) w‖ ≤ C / (1 + ‖w‖) ^ N := by
  have a := (Function.hasTemperateGrowth_norm_sq ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ).hasTemperateGrowth
  have b := (Function.hasTemperateGrowth_norm_sq ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ).hasTemperateGrowth
  let Q (w : ℂ × ℂ) := -π * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)
  have q : Q.HasTemperateGrowth := (Function.HasTemperateGrowth.const (-π)).mul (a.add b)
  obtain ⟨k, C, c0, c⟩ := q.norm_iteratedFDeriv_le_uniform 3
  refine ⟨6 * (1 + C) ^ 3 * ((k * 3 + N).factorial * exp 2), fun j l w => ?_⟩
  have o : 1 ≤ (1 + C) * (1 + ‖w‖) ^ k := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by simp))
  rw [show (fun w : ℂ × ℂ => gauss w.1 * gauss w.2) = exp ∘ Q by ext; simp [gauss, Q, ← exp_add]; ring]
  refine (norm_iteratedFDeriv_comp_le contDiff_exp q.1 (by simp) w (C := exp (Q w)) (D := (1 + C) * (1 + ‖w‖) ^ k)
    (fun i _ => by simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate])
    fun i a b => (c i (b.trans l) w).trans (le_trans (by gcongr; linarith) (le_self_pow₀ o (by omega)))).trans ?_
  have e : Q w ≤ 2 - (1 + ‖w‖) := by
    have : ‖w‖ ^ 2 ≤ ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by obtain h | h := max_choice ‖w.1‖ ‖w.2‖ <;> simp [Prod.norm_def, h]
    simp only [Q]; nlinarith [two_le_pi, sq_nonneg (‖w‖ - 1), sq_nonneg ‖w‖]
  have f := (div_le_iff₀' (by positivity)).1 (pow_div_factorial_le_exp (1 + ‖w‖) (by positivity) (k * 3 + N))
  have g : (j.factorial : ℝ) ≤ 6 := by exact_mod_cast Nat.factorial_le l
  rw [le_div_iff₀ (by positivity)]
  calc _ ≤ 6 * exp (2 - (1 + ‖w‖)) * ((1 + C) * (1 + ‖w‖) ^ k) ^ 3 * (1 + ‖w‖) ^ N := by gcongr
    _ = 6 * (1 + C) ^ 3 * ((1 + ‖w‖) ^ (k * 3 + N) * exp (2 - (1 + ‖w‖))) := by rw [pow_add, pow_mul, mul_pow]; ring
    _ ≤ 6 * (1 + C) ^ 3 * ((k * 3 + N).factorial * exp (1 + ‖w‖) * exp (2 - (1 + ‖w‖))) := by gcongr
    _ = _ := by rw [mul_assoc _ (exp _), ← exp_add, add_sub_cancel]

theorem Small.deriv_eq_zero {k} (h : Small k ρ c ψ) {v : Vec n} (b : ρ < ‖v‖) (j) : iteratedFDeriv ℝ j ψ v = 0 :=
  by_contra fun z => b.not_ge (mem_closedBall_zero_iff.1 (closure_minimal (fun v z => mem_closedBall_zero_iff.2 (h.radius v z))
    Metric.isClosed_closedBall (support_iteratedFDeriv_subset j z)))

theorem contDiff_kernel (h : Bump ψ) : ContDiff ℝ ∞ (kernel ψ) := by have := h.smooth; unfold kernel; fun_prop

variable (n) in
theorem exists_kernel_le (N : ℕ) : ∃ C ≥ 0, ∀ {ψ : Vec n → ℝ}, Bump ψ → ∀ (w : (ℂ × ℂ) × Vec n) c, (∀ j ≤ 3, ‖iteratedFDeriv ℝ j ψ w.2‖ ≤ c) →
    ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (kernel ψ) w‖ ≤ C * c / (1 + ‖w.1‖) ^ N := by
  obtain ⟨C, h⟩ := exists_gauss_le N
  have C0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0 (by simp) 0)
  refine ⟨2 ^ 3 * C, by positivity, fun {ψ} b w c le j l => ?_⟩
  have c0 := (norm_nonneg _).trans (le j l)
  have s : ContDiff ℝ ∞ fun w : ℂ × ℂ => gauss w.1 * gauss w.2 := by fun_prop
  have s₁ := s.comp (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (Vec n)).contDiff
  have s₂ := b.smooth.comp (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (Vec n)).contDiff
  have b₁ (i) := norm_deriv_comp_le s _ (ContinuousLinearMap.norm_fst_le ℝ (ℂ × ℂ) (Vec n)) i w
  have b₂ (i) := norm_deriv_comp_le b.smooth _ (ContinuousLinearMap.norm_snd_le ℝ (ℂ × ℂ) (Vec n)) i w
  have e : kernel ψ = fun w => ((fun w : ℂ × ℂ => gauss w.1 * gauss w.2) ∘ ContinuousLinearMap.fst ℝ (ℂ × ℂ) (Vec n)) w *
      (ψ ∘ ContinuousLinearMap.snd ℝ (ℂ × ℂ) (Vec n)) w := by ext; simp [kernel]
  rw [e]
  generalize (fun w : ℂ × ℂ => gauss w.1 * gauss w.2) ∘ ContinuousLinearMap.fst ℝ (ℂ × ℂ) (Vec n) = f at s₁ b₁
  generalize ψ ∘ ContinuousLinearMap.snd ℝ (ℂ × ℂ) (Vec n) = g at s₂ b₂
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at b₁ b₂
  refine (norm_iteratedFDeriv_mul_le s₁ s₂ w (n := j) (by simp)).trans ?_
  calc _ ≤ ∑ i ∈ .range (j + 1), j.choose i * (C / (1 + ‖w.1‖) ^ N) * c := by
        gcongr with i m
        · exact (b₁ i).trans (h _ (by simp at m; omega) _)
        · exact (b₂ _).trans (le _ (by omega))
    _ = 2 ^ j * C * c / (1 + ‖w.1‖) ^ N := by simp only [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
    _ ≤ _ := by gcongr; norm_num

def lin (u : ℝ) (t : Vec n) (η : ℂ) : Par n →L[ℝ] (ℂ × ℂ) × Vec n := LinearMap.toContinuousLinearMap
  { toFun y := (u • (y.2.2.2 ⬝ᵥ t, y.1 ⬝ᵥ t), side y t η)
    map_add' _ _ := by ext <;> simp [side] <;> ring
    map_smul' _ _ := by ext <;> simp [side] <;> ring }

theorem norm_parts (y : Par n) : ‖y.1‖ ≤ ‖y‖ ∧ ‖y.2.1‖ ≤ ‖y‖ ∧ ‖y.2.2.1‖ ≤ ‖y‖ ∧ ‖y.2.2.2‖ ≤ ‖y‖ := by simp [Prod.norm_def]

theorem norm_side_le (y : Par n) (t η) : ‖side y t η‖ ≤ (n * ‖t‖ + ‖η‖) * ‖y‖ := by
  obtain ⟨-, a, b, -⟩ := norm_parts y
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_add_le_of_le (norm_dot_le ..) (norm_mul_le ..)).trans ?_
  grw [norm_le_pi_norm y.2.1 i, norm_le_pi_norm y.2.2.1 i, a, b]; linarith

theorem norm_dots_le (y : Par n) (t) : ‖(y.2.2.2 ⬝ᵥ t, y.1 ⬝ᵥ t)‖ ≤ n * (‖y‖ * ‖t‖) := by
  obtain ⟨a, -, -, b⟩ := norm_parts y
  exact max_le ((norm_dot_le ..).trans (by gcongr)) ((norm_dot_le ..).trans (by gcongr))

def Apart (U : Set (Par n)) (l ρ R τ : ℝ) (t : Vec n) : Prop := ∀ y ∈ U, ∀ η, ‖side y t η‖ ≤ ρ →
  ‖η‖ ≤ R * (1 + ‖t‖) ∧ (1 + ‖t‖) * (1 + exp (-τ)) ≤ R * (1 + exp (-τ) * ‖outer l y t η‖)

variable (n) in
theorem exists_term_le (N : ℕ) : ∃ C ≥ 0, ∀ {ψ : Vec n → ℝ} {c U l ρ R τ t}, Small 3 ρ c ψ → IsOpen U → 0 < l → 1 ≤ R → Apart U l ρ R τ t →
    Reg U 3 (term ψ l τ t) (C * c * R ^ (N + 12) / l ^ 2 / ((1 + ‖t‖) * (1 + exp (-τ))) ^ N) := by
  obtain ⟨C, C0, h⟩ := exists_kernel_le n (N + 7)
  refine ⟨π * (n + 1) ^ 3 * C, by positivity, fun {ψ c U l ρ R τ t} s o p R1 ap => ?_⟩
  have c0 := s.nonneg; have u0 := exp_pos (-τ); have t0 := norm_nonneg t
  obtain ⟨X, hX⟩ : ∃ X, X = (1 + ‖t‖) * (1 + exp (-τ)) := ⟨_, rfl⟩
  have tu := mul_nonneg u0.le t0
  have X1 : 1 ≤ X := by linarith
  have each (η : ℂ) : Reg U 3 (fun y => kernel ψ (exp (-τ) • outer l y t η, side y t η))
      ((Metric.closedBall 0 (R * X)).indicator (fun _ => C * c / (X / R) ^ (N + 7) * ((n + 1) * (R * X)) ^ 3) η) := by
    have e (y) : (exp (-τ) • outer l y t η, side y t η) = lin (exp (-τ)) t η y + ((0, -(exp (-τ) • (η / l))), 0) := by
      simp [lin, outer, sub_eq_add_neg]
    simp only [e]
    refine .of_affine (contDiff_kernel s.bump) _ _ fun j b y m => ?_
    rw [← e]
    obtain far | near := lt_or_ge ρ ‖side y t η‖
    · have := h s.bump (exp (-τ) • outer l y t η, side y t η) 0 (fun j _ => by simp [s.deriv_eq_zero far]) j b
      rw [mul_zero, zero_div] at this
      exact (mul_nonpos_of_nonpos_of_nonneg this (by positivity)).trans (indicator_nonneg (fun _ _ => by positivity) _)
    obtain ⟨a₁, a₂⟩ := ap y m η near
    have a₁ : ‖η‖ ≤ R * X := a₁.trans (by gcongr; linarith)
    have RX : X ≤ R * X := le_mul_of_one_le_left (by linarith) R1
    have A : ‖lin (exp (-τ)) t η‖ ≤ (n + 1) * (R * X) := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => max_le
      (show ‖exp (-τ) • (y.2.2.2 ⬝ᵥ t, y.1 ⬝ᵥ t)‖ ≤ _ by
        grw [norm_smul, norm_dots_le, Real.norm_of_nonneg u0.le]
        calc _ = n * (exp (-τ) * ‖t‖) * ‖y‖ := by ring
          _ ≤ _ := by gcongr ?_ * ?_ * _ <;> linarith)
      ((norm_side_le y t η).trans (by rw [add_one_mul]; gcongr; linarith))
    rw [indicator_of_mem (mem_closedBall_zero_iff.2 a₁)]
    refine mul_le_mul ((h s.bump _ c (fun j b => s.le j b _) j b).trans ?_) ((pow_le_pow_left₀ (norm_nonneg _) A j).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by simp) (by linarith)) b)) (by positivity) (by positivity)
    gcongr
    rwa [div_le_iff₀' (by linarith), hX, norm_smul, Real.norm_of_nonneg u0.le]
  have := (Reg.integral (μ := volume) o each ((integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne))
    fun y _ => ((contDiff_kernel s.bump).continuous.comp (by unfold outer side; fun_prop)).aestronglyMeasurable).smul ((exp (-τ) / l) ^ 2)
  refine (this.congr fun y => term_eq p).mono ?_
  rw [integral_indicator_const _ measurableSet_closedBall, measureReal_def, Complex.volume_closedBall, ← hX, abs_of_nonneg (sq_nonneg _),
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi, smul_eq_mul]
  grw [show exp (-τ) ≤ X by linarith]
  apply le_of_eq; rw [div_pow X R]; field_simp; ring

instance instCountableGaussianInt : Countable GaussianInt := Function.Injective.countable (f := fun z : GaussianInt => (z.re, z.im))
  fun _ _ e => Zsqrtd.ext (congrArg Prod.fst e) (congrArg Prod.snd e)

def ball (a : Atom n → ℝ) (ψ : Vec n → ℝ) (l : ℝ) (t : Vec n) (τ : ℝ) (y : Par n) : ℝ := ∑' s, a s * term ψ l τ (t + atomVec s) y

theorem continuous_term (h : Bump ψ) : Continuous fun τ => term ψ l τ t y :=
  .mul (by fun_prop) (continuous_blur h continuous_const (by fun_prop))

theorem measurable_ball (h : Bump ψ) (a) : Measurable fun τ => ball a ψ l t τ y :=
  Measurable.tsum fun _ => ((continuous_term h).const_mul _).measurable

variable (n) in
theorem exists_ball_le : ∃ k : ℕ, ∃ C > 0, ∀ {ψ : Vec n → ℝ} {c U l ρ R τ t} {a : Atom n → ℝ}, Small 3 ρ c ψ → IsOpen U → 0 < l → 1 ≤ R → ‖t‖ ≤ 1 →
    (∀ s, |a s| ≤ 1) → (∀ s, a s ≠ 0 → Apart U l ρ R τ (t + atomVec s)) →
    Reg U 3 (ball a ψ l t τ) (C * c * R ^ k / l ^ 2 * exp τ) ∧ ∀ y ∈ U, Summable fun s => a s * term ψ l τ (t + atomVec s) y := by
  obtain ⟨N, sum⟩ := exists_summable n
  obtain ⟨C, C0, h⟩ := exists_term_le n (N + 1)
  let b (s : Atom n) := 2 ^ N * ((1 + ‖atomVec s‖) ^ N)⁻¹
  have sum : Summable b := .mul_left _ <| sum.of_norm_bounded_eventually <| (eventually_le_atom 1).mono fun s b => by
    rw [Real.norm_of_nonneg (by positivity), inv_pow]; gcongr; simp
  have b0 : 0 ≤ ∑' s, b s := tsum_nonneg fun _ => by positivity
  refine ⟨N + 1 + 12, C * ∑' s, b s + 1, by positivity, fun {ψ c U l ρ R τ t a} s o p R1 t1 a1 ap => ?_⟩
  have c0 := s.nonneg
  have each (v) : Reg U 3 (fun y => a v * term ψ l τ (t + atomVec v) y) (C * c * R ^ (N + 1 + 12) / l ^ 2 * exp τ * b v) := by
    by_cases z : a v = 0
    · simpa [z] using Reg.zero (by positivity)
    refine ((h s o p R1 (ap v z)).smul (a v)).mono ((mul_le_of_le_one_left (by positivity) (a1 v)).trans ?_)
    have u0 := exp_pos (-τ); have v0 := norm_nonneg (t + atomVec v)
    calc _ ≤ C * c * R ^ (N + 1 + 12) / l ^ 2 / (((1 + ‖atomVec v‖) / 2) ^ N * exp (-τ)) := by
          rw [pow_succ _ N]; gcongr _ / (?_ ^ _ * ?_) <;> nlinarith [norm_le_add_norm_add' t (atomVec v)]
      _ = _ := by simp only [b, div_pow, exp_neg]; field_simp
  refine ⟨(Reg.tsum o each (sum.mul_left _)).mono ?_, fun y m => (sum.mul_left _).of_norm_bounded fun s => (each s).le y m⟩
  rw [tsum_mul_left]
  calc _ = (C * ∑' s, b s) * c * R ^ (N + 1 + 12) / l ^ 2 * exp τ := by ring
    _ ≤ _ := by gcongr; simp

theorem reg_zero (s : Small 3 ρ c ψ) (o : IsOpen U) (l1 : 1 ≤ l) (q : ∀ y ∈ U, ‖y.2.2.1‖ ≤ 2) (neg : τ ≤ 0) :
    Reg U 3 (fun y => term ψ l τ 0 y - ψ 0) (2 * c * l ^ 3 * exp τ * moment 3) := by
  have c0 := s.nonneg; have e1 := exp_le_one_iff.2 neg
  have each (ζ : ℂ) : Reg U 3 (fun y => ψ (ζ • (exp τ * l) • y.2.2.1) - ψ 0) (2 * c * (exp τ * (l * (1 + ‖ζ‖)) ^ 3)) := by
    let A : Par n →L[ℝ] Vec n := ζ • (exp τ * l) • (ContinuousLinearMap.fst ℝ _ _ ∘L .snd ℝ _ _ ∘L .snd ℝ _ _)
    have o : 1 ≤ l * (1 + ‖ζ‖) := one_le_mul_of_one_le_of_one_le l1 (by simp)
    have a (y) : ‖A y‖ ≤ exp τ * (l * (1 + ‖ζ‖)) * ‖y.2.2.1‖ := by
      show ‖ζ • (exp τ * l) • y.2.2.1‖ ≤ _
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]; linarith [show 0 ≤ exp τ * l * ‖y.2.2.1‖ by positivity]
    refine (Reg.of_affine (s.bump.smooth.sub (contDiff_const (c := ψ 0))) A 0 fun j b y m => ?_).congr fun _ => by rw [add_zero]; rfl
    obtain rfl | z := eq_or_ne j 0
    · have := (s.diff (A y)).abs_le 0
      simp only [norm_iteratedFDeriv_zero, add_zero, zero_add, pow_zero, mul_one, Real.norm_eq_abs] at this ⊢
      grw [this, a, q y m, ← le_self_pow₀ o three_ne_zero]; linarith
    rw [fun_iteratedFDeriv_sub_apply (s.bump.smooth.contDiffAt.of_le (by simp)) contDiffAt_const, iteratedFDeriv_const_of_ne z, Pi.zero_apply, sub_zero]
    grw [s.le j b, A.opNorm_le_bound (M := exp τ * (l * (1 + ‖ζ‖))) (by positivity) fun y => by grw [a, (norm_parts y).2.2.1], mul_pow (exp τ),
      pow_le_of_le_one (exp_pos _).le e1 z]
    gcongr; linarith
  have cont := s.bump.continuous
  have := Reg.integral (μ := volume) o (C := fun ζ => 2 * c * l ^ 3 * exp τ * (gauss ζ * (1 + ‖ζ‖) ^ 3))
    (fun ζ => ((each ζ).smul (gauss ζ)).mono (le_of_eq (by rw [abs_gauss]; ring))) ((integrable_moment 3).const_mul _)
    fun _ _ => Continuous.aestronglyMeasurable (by fun_prop)
  rw [integral_const_mul] at this
  refine this.congr fun y => ?_
  have i := integrable_blur s.bump 0 ((exp τ * l) • y.2.2.1)
  simp only [zero_add] at i
  simp only [smul_eq_mul, mul_sub]
  rw [integral_sub i (integrable_gauss.mul_const _), integral_mul_const, integral_gauss]
  simp [term, blur_eq, show side y 0 0 = 0 by ext; simp [side]]

def signOf (k : Atom n →+ ℤ) (s : Atom n) : ℝ := cos (k s * π)

theorem abs_signOf (k : Atom n →+ ℤ) (s) : |signOf k s| ≤ 1 := abs_cos_le_one _

@[simp] theorem signOf_zero (k : Atom n →+ ℤ) : signOf k 0 = 1 := by simp [signOf]

end FormsAsCovers.Infinity.Polar
