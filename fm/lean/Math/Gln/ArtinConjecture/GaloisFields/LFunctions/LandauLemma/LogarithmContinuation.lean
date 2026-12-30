import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.Convex
set_option autoImplicit false
open Filter Topology Complex Metric
noncomputable section
namespace ArtinGaloisProofs.e_landau
variable {ι : Type*}

def ser (b : ι → ℂ) (L : ι → ℝ) (z : ℂ) : ℂ := ∑' i, b i * cexp (-(L i : ℂ) * z)

def Cv (b : ι → ℂ) (L : ι → ℝ) : Prop := ∀ x : ℝ, 0 < x → Summable fun i => ‖b i‖ * Real.exp (-(L i) * x)

variable {b : ι → ℂ} {L : ι → ℝ}

theorem norm_ser_term (b : ℂ) (l : ℝ) (z : ℂ) : ‖b * cexp (-(l : ℂ) * z)‖ = ‖b‖ * Real.exp (-l * z.re) := by
  simp [Complex.norm_exp]

theorem isOpen_re_gt (x : ℝ) : IsOpen {z : ℂ | x < z.re} := isOpen_lt continuous_const Complex.continuous_re

theorem dbound (hL : ∀ i, 0 ≤ L i) {x : ℝ} (hx : 0 < x) (n : ℕ) (i : ι) (w : ℂ) (hw : x < w.re) :
    ‖b i * (-(L i : ℂ)) ^ n * cexp (-(L i : ℂ) * w)‖ ≤
      (n.factorial : ℝ) / (x / 2) ^ n * (‖b i‖ * Real.exp (-(L i) * (x / 2))) := by
  have h1 : (x / 2 * L i) ^ n / n.factorial ≤ Real.exp (x / 2 * L i) :=
    Real.pow_div_factorial_le_exp _ (mul_nonneg (by linarith) (hL i)) n
  have h2 : L i ^ n ≤ (n.factorial : ℝ) / (x / 2) ^ n * Real.exp (x / 2 * L i) := by
    rw [div_le_iff₀ (by positivity), mul_pow] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  rw [norm_ser_term, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hL i)]
  calc ‖b i‖ * L i ^ n * Real.exp (-(L i) * w.re)
      ≤ ‖b i‖ * ((n.factorial : ℝ) / (x / 2) ^ n * Real.exp (x / 2 * L i)) * Real.exp (-(L i) * x) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) ?_ (Real.exp_pos _).le (by positivity)
        exact Real.exp_le_exp.2 (by nlinarith [hL i])
    _ = _ := by
        rw [show (-(L i) * (x / 2)) = x / 2 * L i + -(L i) * x by ring, Real.exp_add]
        ring

theorem deriv_term (b : ℂ) (l : ℝ) (n : ℕ) (z : ℂ) :
    deriv (fun w => b * (-(l : ℂ)) ^ n * cexp (-(l : ℂ) * w)) z = b * (-(l : ℂ)) ^ (n + 1) * cexp (-(l : ℂ) * z) := by
  have h := (((hasDerivAt_id z).const_mul (-(l : ℂ))).cexp.const_mul (b * (-(l : ℂ)) ^ n))
  simp only [id_eq, mul_one] at h
  rw [h.deriv]; ring

theorem iter_ser (hL : ∀ i, 0 ≤ L i) (hs : Cv b L) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∀ z : ℂ, x < z.re → iteratedDeriv n (ser b L) z = ∑' i, b i * (-(L i : ℂ)) ^ n * cexp (-(L i : ℂ) * z) := by
  induction n with
  | zero => intro z _; simp [ser]
  | succ n ih =>
    intro z hz
    have h := hasSum_deriv_of_summable_norm (U := {z : ℂ | x < z.re}) (z := z)
      (F := fun i w => b i * (-(L i : ℂ)) ^ n * cexp (-(L i : ℂ) * w))
      ((hs (x / 2) (by linarith)).mul_left ((n.factorial : ℝ) / (x / 2) ^ n))
      (fun i => by fun_prop) (isOpen_re_gt x) (fun i w hw => dbound hL hx n i w hw) hz
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq (eventually_of_mem ((isOpen_re_gt x).mem_nhds hz) ih),
      ← h.tsum_eq]
    exact tsum_congr fun i => deriv_term (b i) (L i) n z

theorem diff_ser (hL : ∀ i, 0 ≤ L i) (hs : Cv b L) : DifferentiableOn ℂ (ser b L) {z : ℂ | 0 < z.re} := by
  intro z hz
  have hz : 0 < z.re := hz
  have h := differentiableOn_tsum_of_summable_norm (U := {w : ℂ | z.re / 2 < w.re})
    (F := fun i w => b i * cexp (-(L i : ℂ) * w)) (hs (z.re / 2) (by linarith)) (fun i => by fun_prop)
    (isOpen_re_gt _) (fun i w (hw : z.re / 2 < w.re) => by
      rw [norm_ser_term]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [hL i])) (norm_nonneg _))
  exact ((h.differentiableAt ((isOpen_re_gt _).mem_nhds (show z.re / 2 < z.re by linarith))).differentiableWithinAt :)

theorem hasSum_exp (x : ℝ) : HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

theorem landau_ser {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (hL : ∀ i, 0 ≤ L i) (hs : Cv (fun i => (c i : ℂ)) L)
    {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 r))
    (he : ∀ z ∈ ball (0 : ℂ) r, 0 < z.re → f z = ser (fun i => (c i : ℂ)) L z) :
    Summable fun i => c i * Real.exp (L i * (r / 4)) := by
  have hx : 0 < r / 4 := by positivity
  have hsub : ball ((r / 4 : ℝ) : ℂ) (3 * r / 4) ⊆ ball 0 r := by
    refine ball_subset_ball' ?_
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx.le]; linarith
  have hz : ((-(r / 4) : ℝ) : ℂ) ∈ ball ((r / 4 : ℝ) : ℂ) (3 * r / 4) := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have H := hasSum_taylorSeries_on_ball (hf.mono hsub) hz
  have hd : ∀ n, iteratedDeriv n f ((r / 4 : ℝ) : ℂ) =
      ((∑' i, c i * (-(L i)) ^ n * Real.exp (-(L i) * (r / 4)) : ℝ) : ℂ) := by
    intro n
    have hm : ball (0 : ℂ) r ∩ {z | 0 < z.re} ∈ 𝓝 ((r / 4 : ℝ) : ℂ) :=
      inter_mem (isOpen_ball.mem_nhds (hsub (mem_ball_self (by positivity))))
        ((isOpen_re_gt 0).mem_nhds (by simpa using hx))
    rw [Filter.EventuallyEq.iteratedDeriv_eq n (eventually_of_mem hm fun w hw => he w hw.1 hw.2),
      iter_ser hL hs (x := r / 8) (by positivity) n _ (by simp; linarith), Complex.ofReal_tsum]
    refine tsum_congr fun i => ?_
    push_cast
    rfl
  have H' : HasSum (fun n : ℕ => (r / 2) ^ n / n.factorial * ∑' i, c i * L i ^ n * Real.exp (-(L i) * (r / 4)))
      (f ((-(r / 4) : ℝ) : ℂ)).re := by
    convert! Complex.hasSum_re H using 1
    funext n
    rw [hd n, smul_eq_mul, smul_eq_mul, ← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, ← tsum_mul_left,
      ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [show -(r / 4) - r / 4 = -(r / 2) by ring, neg_pow (r / 2), neg_pow (L i)]
    have : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    linear_combination -(c i * L i ^ n * (r / 2) ^ n * Real.exp (-(L i) * (r / 4)) / n.factorial) * this
  refine summable_of_sum_le (fun i => mul_nonneg (hc i) (Real.exp_pos _).le) (c := (f ((-(r / 4) : ℝ) : ℂ)).re) fun s => ?_
  have h1 : HasSum (fun n : ℕ => ∑ i ∈ s, c i * Real.exp (-(L i) * (r / 4)) * ((r / 2 * L i) ^ n / n.factorial))
      (∑ i ∈ s, c i * Real.exp (L i * (r / 4))) := by
    refine hasSum_sum fun i _ => ?_
    have := (hasSum_exp (r / 2 * L i)).mul_left (c i * Real.exp (-(L i) * (r / 4)))
    rwa [mul_assoc (c i), ← Real.exp_add, show -(L i) * (r / 4) + r / 2 * L i = L i * (r / 4) by ring] at this
  refine hasSum_le (fun n => ?_) h1 H'
  have hsum : Summable fun i => c i * L i ^ n * Real.exp (-(L i) * (r / 4)) := by
    refine Summable.of_nonneg_of_le (fun i => by have := hc i; have := hL i; positivity) (fun i => ?_)
      ((hs (r / 16) (by positivity)).mul_left ((n.factorial : ℝ) / (r / 16) ^ n))
    have h := dbound (b := fun i => (c i : ℂ)) hL (x := r / 8) (by positivity) n i ((r / 4 : ℝ) : ℂ) (by simp; linarith)
    rw [show r / 8 / 2 = r / 16 by ring, norm_ser_term] at h
    simpa [abs_of_nonneg (hc i), abs_of_nonneg (hL i)] using h
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum s fun i _ => by have := hc i; have := hL i; positivity)
    (by positivity))
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem log_cont {Z G : ℂ → ℂ} (hZ : DifferentiableOn ℂ Z {z : ℂ | 0 < z.re}) (hG : MeromorphicAt G 0)
    (he : ∀ z : ℂ, 0 < z.re → G z = cexp (Z z)) :
    ∃ n : ℤ, meromorphicOrderAt G 0 = n ∧ ∃ r : ℝ, 0 < r ∧ ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 r) ∧
      ∀ z ∈ ball (0 : ℂ) r, 0 < z.re → Z z = n * Complex.log z + f z := by
  have hne : meromorphicOrderAt G 0 ≠ ⊤ := by
    intro h
    have hev := meromorphicOrderAt_eq_top_iff.1 h
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) => by simpa using hx.ne')
      exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
    obtain ⟨x, hx, hx0⟩ := ((ht.eventually hev).and self_mem_nhdsWithin).exists
    rw [he (x : ℂ) (by simpa using hx0)] at hx
    exact Complex.exp_ne_zero _ hx
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hne
  obtain ⟨g, hg, hg0, hev⟩ := (meromorphicOrderAt_eq_int_iff hG).1 hn.symm
  have hs : ∀ᶠ z in 𝓝 (0 : ℂ), g z / g 0 ∈ slitPlane :=
    (hg.continuousAt.div_const (g 0)).preimage_mem_nhds (isOpen_slitPlane.mem_nhds (by simp [hg0]))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hg.eventually_analyticAt.and (hs.and (eventually_nhdsWithin_iff.1 hev)))
  let h : ℂ → ℂ := fun z => Complex.log (g z / g 0) + Complex.log (g 0)
  have hh : DifferentiableOn ℂ h (ball 0 r) := fun z hz =>
    ((((hball z hz).1.differentiableAt.div_const (g 0)).clog (hball z hz).2.1).add_const _).differentiableWithinAt
  let W : Set ℂ := ball 0 r ∩ {z | 0 < z.re}
  have hWo : IsOpen W := isOpen_ball.inter (isOpen_re_gt 0)
  let d : ℂ → ℂ := fun z => Z z - ((n : ℂ) * Complex.log z + h z)
  have hd : DifferentiableOn ℂ d W := by
    refine (hZ.mono Set.inter_subset_right).sub (DifferentiableOn.add (fun z hz => ?_) (hh.mono Set.inter_subset_left))
    exact ((differentiableAt_id.clog (Or.inl hz.2)).const_mul _).differentiableWithinAt
  have hexp : ∀ z ∈ W, cexp (d z) = 1 := by
    rintro z ⟨hz, hre⟩
    have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hre
    obtain ⟨-, hs', hG'⟩ := hball z hz
    have h3 := hG' hz0
    rw [he z hre, sub_zero, smul_eq_mul] at h3
    have h4 : g z ≠ 0 := fun h0 => by simp [h0] at h3
    simp only [d, h, Complex.exp_sub, Complex.exp_add, Complex.exp_int_mul]
    rw [Complex.exp_log hz0, Complex.exp_log (div_ne_zero h4 hg0), Complex.exp_log hg0, h3, div_mul_cancel₀ _ hg0,
      div_self (mul_ne_zero (zpow_ne_zero _ hz0) h4)]
  have hd0 : W.EqOn (deriv d) 0 := by
    intro z hz
    have h1 := ((hd.differentiableAt (hWo.mem_nhds hz)).hasDerivAt.cexp).deriv
    rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (hWo.mem_nhds hz) hexp), hexp z hz, one_mul] at h1
    simpa using h1.symm
  obtain ⟨a, ha⟩ := hWo.exists_is_const_of_deriv_eq_zero
    ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_re_gt 0)).isPreconnected hd hd0
  refine ⟨n, hn.symm, r, hr, fun z => h z + a, hh.add_const a, fun z hz hre => ?_⟩
  have := ha z ⟨hz, hre⟩
  simp only [d] at this
  linear_combination this

end ArtinGaloisProofs.e_landau
