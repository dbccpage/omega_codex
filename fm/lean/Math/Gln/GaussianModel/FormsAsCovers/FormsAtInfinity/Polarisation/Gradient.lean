import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.PoleRemoval
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LineDeriv.Basic

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open MeasureTheory Set Filter Real FormsAsCovers.Infinity.Unit Matrix Topology
open scoped RealInnerProductSpace

variable {n : ℕ} {ψ φ : Vec n → ℝ} {l τ R c ρ T u : ℝ} {t : Vec n} {y δ : Par n} {U : Set (Par n)}

def plateau (n : ℕ) : ContDiffBump (0 : Vec n) := ⟨2⁻¹, 1, by norm_num, by norm_num⟩

def tilted (r : ℝ) (c : Vec n) (v : Vec n) : ℝ := (r + (c ⬝ᵥ v).re) * plateau n v

theorem bump_tilted (r) (c : Vec n) : Bump (tilted r c) :=
  Bump.mul ⟨(plateau n).contDiff, (plateau n).hasCompactSupport⟩ (contDiff_const.add (Complex.reCLM.contDiff.comp (by unfold dotProduct; fun_prop)))

theorem radius_tilted (r) (c v : Vec n) (h : tilted r c v ≠ 0) : ‖v‖ ≤ 1 :=
  not_lt.1 fun b => right_ne_zero_of_mul h ((plateau n).zero_of_le_dist (by simpa [plateau] using b.le))

theorem tilted_nonneg (v : Vec n) : 0 ≤ tilted 1 0 v := by simpa [tilted] using (plateau n).nonneg

def shortestAtomIntegral (ψ : Vec n → ℝ) (l : ℝ) (t : Vec n) (T : ℝ) (y : Par n) : ℝ := ∫ τ in Iic T, term ψ l τ t y

variable (n) in
theorem exists_shortestAtomIntegral : ∃ k : ℕ, ∀ {ψ : Vec n → ℝ} {c U l ρ R T t}, Small 3 ρ c ψ → Good U l ρ R → exp T ≤ R → Offset U R t →
    Reg U 3 (shortestAtomIntegral ψ l t T) (c * R ^ k / l ^ 2 * exp T) ∧ ∀ y ∈ U, IntegrableOn (term ψ l · t y) (Iic T) := by
  classical
  obtain ⟨k, h⟩ := exists_ball n
  exact ⟨k, fun s g e o => reg_before g.1 (fun τ b => (h (a := fun s => if s = 0 then 1 else 0) s g ((exp_le_exp.2 b).trans e) o.1
    (fun _ => by split_ifs <;> simp) (.inr (.inr o))).1.congr fun _ => by simp [ball]) fun _ => (continuous_term s.bump).measurable⟩

structure SingleAtomHypotheses (U : Set (Par n)) (l R T : ℝ) (t : Vec n) : Prop where
  good : Good U l 1 R
  time : 0 ≤ T
  offset : ∃ R', Offset U R' t

theorem fderiv_le_of_slope {g : Par n → ℝ} {g' : Par n →L[ℝ] ℝ} {k : ℝ → ℝ} (d : HasFDerivAt g g' y) (o : U ∈ 𝓝 y) (c : ContinuousAt k 0)
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < s → y + s • δ ∈ U → g (y + s • δ) - g y ≤ s * k s) : g' δ ≤ k 0 := by
  refine le_of_tendsto_of_tendsto (d.hasLineDerivAt δ).tendsto_slope_zero_right (c.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_iff.2 ?_)
  filter_upwards [h, (Continuous.tendsto' (f := fun s : ℝ => y + s • δ) (by fun_prop) 0 y (by simp)).eventually_mem o] with s a b p
  exact (inv_mul_le_iff₀ p).2 (a p b)

def growth (y δ : Par n) (t : Vec n) : ℝ := ⟪y.2.2.2 ⬝ᵥ t, δ.2.2.2 ⬝ᵥ t⟫ + ⟪y.1 ⬝ᵥ t, δ.1 ⬝ᵥ t⟫

def least : ℝ := exp (-1) ^ 2 * (π / 64 * exp (-π) ^ 2)

theorem least_pos : 0 < least := by unfold least; positivity

theorem term_nonneg : 0 ≤ term (tilted 1 0) l τ t y :=
  mul_nonneg (gauss_pos _).le (integral_nonneg fun _ => mul_nonneg (exp_pos _).le (tilted_nonneg _))

theorem side_eq (y : Par n) (t η) : side y t η = side y t 0 + η • y.2.2.1 := by ext; simp [side]

namespace SingleAtomHypotheses

variable (h : SingleAtomHypotheses U l R T t)
include h

theorem pos : 0 < l := one_pos.trans_le h.good.one

theorem reg (r c) : (∃ C, Reg U 3 (shortestAtomIntegral (tilted r c) l t T) C) ∧ ∀ y ∈ U, IntegrableOn (term (tilted r c) l · t y) (Iic T) := by
  obtain ⟨R', o⟩ := h.offset
  obtain ⟨C, -, s⟩ := exists_small (bump_tilted r c) (radius_tilted r c) 3
  exact ((exists_shortestAtomIntegral n).choose_spec (R := R ⊔ R' ⊔ exp T) s (h.good.mono (by simp)) (by simp) (o.mono (by simp))).imp_left (⟨_, ·⟩)

theorem deriv (r c) (m : y ∈ U) : HasFDerivAt (shortestAtomIntegral (tilted r c) l t T) (fderiv ℝ (shortestAtomIntegral (tilted r c) l t T) y) y :=
  (h.reg r c).1.choose_spec.hasFDerivAt m

theorem eta_le (m : y ∈ U) {r c η} (z : tilted r c (side y t η) ≠ 0) : ‖η‖ ≤ 2 * R := by
  nlinarith [(h.good.side y m t η (radius_tilted _ _ _ z)).1, h.offset.choose_spec.1, h.good.two]

theorem integrable (m : y ∈ U) (r c) : Integrable fun η => kernel (tilted r c) (u • outer l y t η, side y t η) :=
  ((contDiff_kernel (bump_tilted r c)).continuous.comp (by unfold outer side; fun_prop)).integrable_of_hasCompactSupport <|
    .intro (isCompact_closedBall 0 (2 * R)) fun _ b => mul_eq_zero_of_right _ (by_contra fun z => b (mem_closedBall_zero_iff.2 (h.eta_le m z)))

theorem term_le {x r c r' c'} {a b : ℝ} (mx : x ∈ U) (my : y ∈ U) (le : ∀ η, a * kernel (tilted r c) (exp (-τ) • outer l x t η, side x t η) ≤
    b * kernel (tilted r' c') (exp (-τ) • outer l y t η, side y t η)) : a * term (tilted r c) l τ t x ≤ b * term (tilted r' c') l τ t y := by
  rw [term_eq h.pos, term_eq h.pos, mul_left_comm a, mul_left_comm b, ← integral_const_mul a, ← integral_const_mul b]
  exact mul_le_mul_of_nonneg_left (integral_mono ((h.integrable mx r c).const_mul a) ((h.integrable my r' c').const_mul b) le) (sq_nonneg _)

def linear (m : y ∈ U) : ℝ × Vec n →ₗ[ℝ] ℝ where
  toFun a := shortestAtomIntegral (tilted a.1 a.2) l t T y
  map_add' a b := by
    simp only [shortestAtomIntegral, ← integral_add ((h.reg _ _).2 y m) ((h.reg _ _).2 y m)]
    simp only [term, ← mul_add, ← blur_add (bump_tilted _ _) (bump_tilted _ _)]
    congr! 4; ext; simp [tilted]; ring
  map_smul' c a := by
    have e (v : Vec n) : tilted (c • a).1 (c • a).2 v = c * tilted a.1 a.2 v := by simp [tilted]; ring
    simp only [shortestAtomIntegral, term, blur, e, mul_left_comm _ c, integral_const_mul]; rfl

theorem window (m : y ∈ U) (u1 : exp 1 ≤ u) (ul : u ≤ l) (o : u * ‖outer l y t 0‖ ≤ 2⁻¹) (s : ‖side y t 0‖ ≤ 4⁻¹) {f : ℝ → ℝ} {a : ℝ} (a0 : 0 ≤ a)
    (i : IntegrableOn f (Iic T)) (z : ∀ τ, 0 ≤ f τ) (le : ∀ τ, u * exp (-1) ≤ exp (-τ) → a * term (tilted 1 0) l τ t y ≤ f τ) :
    a * (least * (u / l) ^ 2) ≤ ∫ τ in Iic T, f τ := by
  have u0 := (exp_pos 1).trans_le u1; have l0 := h.pos
  have sub : Icc (-log u) (-log u + 1) ⊆ Iic T := fun τ b => by have := (le_log_iff_exp_le u0).2 u1; exact mem_Iic.2 (by linarith [b.2, h.time])
  refine le_trans ?_ (setIntegral_mono_set i (.of_forall z) sub.eventuallyLE)
  refine le_of_eq_of_le (by simp) (setIntegral_mono_on (s := Icc (-log u) (-log u + 1)) (f := fun _ => a * (least * (u / l) ^ 2))
    (integrableOn_const measure_Icc_lt_top.ne) (i.mono_set sub) measurableSet_Icc fun τ b => ?_)
  have b₁ : exp (-τ) ≤ u := (le_log_iff_exp_le u0).1 (by linarith [b.1])
  have b₂ : u * exp (-1) ≤ exp (-τ) := by rw [← exp_log u0, ← exp_add]; gcongr; linarith [b.2]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ a0) (le τ b₂)
  have j := h.integrable (u := exp (-τ)) m 1 0
  have : π / 64 * exp (-π) ^ 2 ≤ ∫ η, kernel (tilted 1 0) (exp (-τ) • outer l y t η, side y t η) := by
    refine le_trans ?_ (setIntegral_le_integral (s := Metric.closedBall 0 8⁻¹) j
      (.of_forall fun _ => mul_nonneg (mul_pos (gauss_pos _) (gauss_pos _)).le (tilted_nonneg _)))
    refine le_of_eq_of_le (by simp [measureReal_def]; ring) (setIntegral_mono_on (f := fun _ => exp (-π) ^ 2)
      (integrableOn_const measure_closedBall_lt_top.ne) j.integrableOn measurableSet_closedBall fun η c => ?_)
    rw [mem_closedBall_zero_iff] at c
    have one : plateau n (side y t η) = 1 := (plateau n).one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by
      grw [side_eq, norm_add_le, norm_smul, s, c, h.good.dir y m]; norm_num [plateau]))
    have w : ‖exp (-τ) • outer l y t η‖ ≤ 1 := by
      have : ‖outer l y t η‖ ≤ ‖outer l y t 0‖ + ‖η‖ / l := by
        simpa [outer, l0.le, div_nonneg, abs_of_pos l0] using norm_sub_le (outer l y t 0) (0, η / l)
      grw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, b₁, this, mul_add, o, c, ul]; field_simp; norm_num
    have g {x : ℂ} (b : ‖x‖ ≤ 1) : exp (-π) ≤ gauss x := exp_le_exp.2 (by nlinarith [pi_pos, pow_le_one₀ (n := 2) (norm_nonneg x) b])
    simpa [kernel, tilted, one, sq] using mul_le_mul (g ((norm_fst_le _).trans w)) (g ((norm_snd_le _).trans w)) (exp_pos _).le (gauss_pos _).le
  rw [term_eq l0]
  calc _ = (u * exp (-1) / l) ^ 2 * (π / 64 * exp (-π) ^ 2) := by unfold least; ring
    _ ≤ _ := by gcongr

theorem across (m : y ∈ U) {c : Vec n} (k : c ⬝ᵥ y.2.2.1 = 0) (c1 : ‖c‖ ≤ 1) (δ) :
    (c ⬝ᵥ side y t 0).re * fderiv ℝ (shortestAtomIntegral (tilted 1 0) l t T) y δ + shortestAtomIntegral (tilted 1 0) l t T y * (c ⬝ᵥ side δ t 0).re -
      fderiv ℝ (shortestAtomIntegral (tilted 0 c) l t T) y δ ≤ 2 * R * (n * ‖δ.2.2.1‖) * shortestAtomIntegral (tilted 1 0) l t T y := by
  let A : Par n →L[ℝ] ℝ := (Complex.reLm ∘ₗ (dotProductBilin ℝ ℝ c)).toContinuousLinearMap ∘L .snd ℝ _ _ ∘L lin 0 t 0
  have key {x} (mx : x ∈ U) (σ : ℝ) (s1 : |σ| ≤ 1) :
      σ * (A x * shortestAtomIntegral (tilted 1 0) l t T x - shortestAtomIntegral (tilted 0 c) l t T x) ≤ 2 * R * ‖c ⬝ᵥ x.2.2.1‖ * shortestAtomIntegral (tilted 1 0) l t T x := by
    have : A x * shortestAtomIntegral (tilted 1 0) l t T x - shortestAtomIntegral (tilted 0 c) l t T x = shortestAtomIntegral (tilted (A x) (-c)) l t T x := by
      show A x • h.linear mx (1, 0) - h.linear mx (0, c) = h.linear mx (A x, -c)
      rw [← map_smul, ← map_sub]; simp
    rw [this]; simp only [shortestAtomIntegral, ← integral_const_mul]
    refine integral_mono (((h.reg _ _).2 x mx).const_mul _) (((h.reg _ _).2 x mx).const_mul _) fun τ => h.term_le mx mx fun η => ?_
    simp only [kernel, mul_left_comm _ (gauss _ * gauss _)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos (gauss_pos _) (gauss_pos _)).le
    rw [show tilted (A x) (-c) (side x t η) = -(η * c ⬝ᵥ x.2.2.1).re * tilted 1 0 (side x t η) by
      have : A x = (c ⬝ᵥ side x t 0).re := rfl
      simp only [tilted, this]; generalize plateau n _ = w; rw [side_eq x t η]; simp [-Complex.mul_re]]
    by_cases z : tilted 1 0 (side x t η) = 0
    · simp [z]
    rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (tilted_nonneg _)
    grw [abs_mul, abs_neg, s1, Complex.abs_re_le_norm, norm_mul, h.eta_le mx z, one_mul]
  have R2 := h.good.two
  have := fderiv_le_of_slope (δ := δ) (k := fun s => 2 * R * (n * ‖δ.2.2.1‖) * shortestAtomIntegral (tilted 1 0) l t T (y + s • δ))
    ((A.hasFDerivAt.fun_mul (h.deriv 1 0 m)).fun_sub (h.deriv 0 c m)) (h.good.1.mem_nhds m)
    (continuousAt_const.mul (HasDerivAt.continuousAt ((h.deriv 1 0 m).hasLineDerivAt δ))) (.of_forall fun s p mx => by
      have a := key mx 1 (by simp); have b := key m (-1) (by simp)
      have z : 0 ≤ shortestAtomIntegral (tilted 1 0) l t T (y + s • δ) := integral_nonneg fun _ => term_nonneg
      have : ‖c ⬝ᵥ (y + s • δ).2.2.1‖ ≤ s * (n * (1 * ‖δ.2.2.1‖)) := by
        grw [← c1, ← norm_dot_le]; simp [k, abs_of_pos p]
      grw [this] at a; rw [k, norm_zero] at b; linarith)
  simp only [zero_smul, add_zero] at this
  exact this

theorem steep (m : y ∈ U) (u1 : exp 1 ≤ u) (ul : u ≤ l) (o : u * ‖outer l y t 0‖ ≤ 2⁻¹) (s : ‖side y t 0‖ ≤ 4⁻¹) (hW : δ.2.1 = 0) (hq : δ.2.2.1 = 0)
    {Δ : ℝ} (p : 0 < Δ) (le : growth y δ t + 2 * R / l * ‖δ.1 ⬝ᵥ t‖ + Δ ≤ 0) :
    π * (u * exp (-1)) ^ 2 * (2 * Δ) * (least * (u / l) ^ 2) ≤ fderiv ℝ (shortestAtomIntegral (tilted 1 0) l t T) y δ := by
  let D := ‖δ.2.2.2 ⬝ᵥ t‖ ^ 2 + ‖δ.1 ⬝ᵥ t‖ ^ 2
  have u0 := (exp_pos 1).trans_le u1; have l0 := h.pos
  have := fderiv_le_of_slope (δ := δ) (k := fun r => -(π * (u * exp (-1)) ^ 2 * (2 * Δ - r * D) * (least * (u / l) ^ 2))) (h.deriv 1 0 m).fun_neg
    (h.good.1.mem_nhds m) (by fun_prop) ?_
  · simpa using this
  filter_upwards [(Continuous.tendsto' (f := fun r : ℝ => 2 * Δ - r * D) (by fun_prop) 0 (2 * Δ) (by simp)).eventually_const_lt (u := 0) (by positivity)]
    with r q r0 mx
  have key (τ) : (1 + π * exp (-τ) ^ 2 * (r * (2 * Δ - r * D))) * term (tilted 1 0) l τ t y ≤ 1 * term (tilted 1 0) l τ t (y + r • δ) :=
    h.term_le m mx fun η => by
      simp only [kernel, show side (y + r • δ) t η = side y t η by ext; simp [side, hW, hq], one_mul]
      by_cases z : tilted 1 0 (side y t η) = 0
      · simp [z]
      rw [← mul_assoc _ _ (tilted ..)]; refine mul_le_mul_of_nonneg_right ?_ (tilted_nonneg _)
      simp only [gauss]
      grw [add_comm 1, add_one_le_exp]
      simp only [← exp_add, exp_le_exp, outer, Prod.smul_mk, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Prod.snd_add, Prod.fst_add, Prod.smul_snd,
        Prod.smul_fst, add_dotProduct, smul_dotProduct, add_sub_right_comm, norm_add_sq_real, real_inner_smul_right, inner_sub_left]
      have b : -⟪η / l, δ.1 ⬝ᵥ t⟫ ≤ 2 * R / l * ‖δ.1 ⬝ᵥ t‖ := by
        grw [neg_le_abs, abs_real_inner_le_norm, norm_div, h.eta_le m z, Complex.norm_real, Real.norm_of_nonneg l0.le]
      have := mul_le_mul_of_nonneg_left (add_le_add le b) (show 0 ≤ π * exp (-τ) ^ 2 * r by positivity)
      simp only [D, growth] at this ⊢; linarith
  have i₁ := (h.reg 1 0).2 _ mx; have i₂ := (h.reg 1 0).2 _ m
  have := h.window m u1 ul o s (a := π * (u * exp (-1)) ^ 2 * (r * (2 * Δ - r * D))) (by positivity) (i₁.sub i₂)
    (fun τ => by
      have := mul_nonneg (show 0 ≤ π * exp (-τ) ^ 2 * (r * (2 * Δ - r * D)) by positivity) (term_nonneg (l := l) (τ := τ) (t := t) (y := y))
      simp only [Pi.sub_apply]; linarith [key τ])
    fun τ b => by have := term_nonneg (l := l) (τ := τ) (t := t) (y := y); grw [b]; simp only [Pi.sub_apply]; linarith [key τ]
  rw [integral_sub' i₁ i₂] at this
  simp only [shortestAtomIntegral]; linarith

end SingleAtomHypotheses

end FormsAsCovers.Infinity.Polar
