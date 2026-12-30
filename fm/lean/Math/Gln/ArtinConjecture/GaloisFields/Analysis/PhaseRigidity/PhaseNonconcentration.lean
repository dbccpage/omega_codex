import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option autoImplicit false
open Filter Topology MeasureTheory Complex Metric
noncomputable section
namespace ArtinGaloisProofs.e_limit

lemma term_le {C : ℝ} {a : ℕ → ℂ} (h0 : a 0 = 0) (h : ∀ n, ‖a n‖ ≤ C * n) {u : ℂ} (hu : 3 ≤ u.re)
    (n : ℕ) : ‖a n * (n : ℂ) ^ (-u)‖ ≤ C * (n : ℝ) ^ (-2 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h0]
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn]
  have h1 : (n : ℝ) ^ (-u).re ≤ (n : ℝ) ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by simp only [neg_re]; linarith)
  calc ‖a n‖ * (n : ℝ) ^ (-u).re ≤ C * n * (n : ℝ) ^ (-3 : ℝ) :=
        mul_le_mul (h n) h1 (by positivity) ((norm_nonneg _).trans (h n))
    _ = _ := by
        rw [mul_assoc, show (-2 : ℝ) = 1 + -3 by norm_num,
          Real.rpow_add (by exact_mod_cast hn), Real.rpow_one]

lemma summable_mul_rpow_neg_two (C : ℝ) : Summable fun n : ℕ => C * (n : ℝ) ^ (-2 : ℝ) :=
  (Real.summable_nat_rpow.2 (by norm_num)).mul_left C

lemma dir_lim {C : ℝ} {a : ℕ → ℕ → ℂ} {l : ℕ → ℂ} (h0 : ∀ e, a e 0 = 0)
    (h : ∀ e n, ‖a e n‖ ≤ C * n) (hl : ∀ n, Tendsto (fun e => a e n) atTop (𝓝 (l n))) {u : ℂ}
    (hu : 3 ≤ u.re) :
    Tendsto (fun e => ∑' n : ℕ, a e n * (n : ℂ) ^ (-u)) atTop (𝓝 (∑' n : ℕ, l n * (n : ℂ) ^ (-u))) :=
  tendsto_tsum_of_dominated_convergence (summable_mul_rpow_neg_two C) (fun n => (hl n).mul_const _)
    (Eventually.of_forall fun e n => term_le (h0 e) (h e) hu n)

lemma dir_top {C : ℝ} {l : ℕ → ℂ} (h0 : l 0 = 0) (h1 : l 1 = 0) (h : ∀ n, ‖l n‖ ≤ C * n) :
    Tendsto (fun σ : ℝ => ∑' n : ℕ, l n * (n : ℂ) ^ (-(σ : ℂ))) atTop (𝓝 0) := by
  have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (g := fun _ : ℕ => (0 : ℂ))
    (f := fun (σ : ℝ) (n : ℕ) => l n * (n : ℂ) ^ (-(σ : ℂ))) (summable_mul_rpow_neg_two C) ?_ ?_
  · simpa using this
  · intro n
    by_cases hn : 2 ≤ n
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      have e1 : ∀ σ : ℝ, ‖l n * (n : ℂ) ^ (-(σ : ℂ))‖ = ‖l n‖ * ((n : ℝ)⁻¹) ^ σ := fun σ => by
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity)]
        simp
      simp only [e1]
      have h2 : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hn)
      have h3 : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
      simpa using (tendsto_rpow_atTop_of_base_lt_one _ (by linarith) h2).const_mul ‖l n‖
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp [h0, h1]
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with σ hσ n
    exact term_le h0 h (by simpa using hσ) n

lemma coef {g : ℕ → ℂ → ℂ} {c : ℂ} {M : ℝ} (k : ℕ)
    (hd : ∀ e, DifferentiableOn ℂ (g e) (closedBall c 1))
    (hM : ∀ e, ∀ z ∈ closedBall c 1, ‖g e z‖ ≤ M)
    (hl : ∀ z ∈ sphere c 1, ∃ l, Tendsto (fun e => g e z) atTop (𝓝 l)) :
    ∃ L, Tendsto (fun e => iteratedDeriv k (g e) c) atTop (𝓝 L) := by
  choose G hG using hl
  have hmem : ∀ θ : ℝ, circleMap c 1 θ ∈ sphere c 1 := fun θ => circleMap_mem_sphere c zero_le_one θ
  let w : ℝ → ℂ := fun θ => deriv (circleMap c 1) θ * (1 / (circleMap c 1 θ - c) ^ (k + 1))
  have hw : ∀ θ, ‖w θ‖ = 1 := fun θ => by
    simp [w, deriv_circleMap, norm_pow, circleMap_sub_center]
  have hcont : ∀ e, Continuous fun θ => w θ * g e (circleMap c 1 θ) := by
    intro e
    refine Continuous.mul ?_ ((hd e).continuousOn.comp_continuous (continuous_circleMap c 1)
      fun θ => sphere_subset_closedBall (hmem θ))
    simp only [w, deriv_circleMap]
    refine ((continuous_circleMap 0 1).mul continuous_const).mul (continuous_const.div
      (((continuous_circleMap c 1).sub continuous_const).pow _) fun θ => pow_ne_zero _ ?_)
    exact sub_ne_zero.2 (circleMap_ne_center one_ne_zero)
  have ht := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (a := 0)
    (b := 2 * Real.pi) (μ := volume) (l := atTop)
    (F := fun e θ => w θ * g e (circleMap c 1 θ)) (f := fun θ => w θ * G _ (hmem θ)) (fun _ => M)
    (Eventually.of_forall fun e => (hcont e).aestronglyMeasurable)
    (Eventually.of_forall fun e => Eventually.of_forall fun θ _ => by
      simp only [norm_mul, hw, one_mul]
      exact hM e _ (sphere_subset_closedBall (hmem θ)))
    intervalIntegrable_const (Eventually.of_forall fun θ _ => (hG _ (hmem θ)).const_mul _)
  have e1 : ∀ e, (∫ θ in (0 : ℝ)..2 * Real.pi, w θ * g e (circleMap c 1 θ)) =
      (2 * Real.pi * I / k.factorial) * iteratedDeriv k (g e) c := fun e => by
    rw [← smul_eq_mul (2 * Real.pi * I / k.factorial : ℂ),
      ← (hd e).circleIntegral_one_div_sub_center_pow_smul one_pos k]
    simp only [circleIntegral, w, smul_eq_mul, mul_assoc]
  simp only [e1] at ht
  exact ⟨_, (ht.const_mul (2 * Real.pi * I / k.factorial : ℂ)⁻¹).congr fun e =>
    inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero, Nat.factorial_ne_zero]) _⟩

lemma disk {g : ℕ → ℂ → ℂ} {c : ℂ} {M ρ ρ' : ℝ} (h1 : 1 ≤ ρ) (h0 : 0 < ρ') (hρ : ρ' < ρ)
    (hd : ∀ e, DifferentiableOn ℂ (g e) (closedBall c ρ))
    (hM : ∀ e, ∀ z ∈ closedBall c ρ, ‖g e z‖ ≤ M)
    (hl : ∀ z ∈ sphere c 1, ∃ l, Tendsto (fun e => g e z) atTop (𝓝 l)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball c ρ') ∧
      ∀ u ∈ ball c ρ', Tendsto (fun e => g e u) atTop (𝓝 (F u)) := by
  have hb : closedBall c 1 ⊆ closedBall c ρ := closedBall_subset_closedBall h1
  choose L hL using fun k => coef k (fun e => (hd e).mono hb) (fun e z hz => hM e z (hb hz)) hl
  have hρ0 : 0 < ρ := by linarith
  have hb1 : ∀ e k, ‖iteratedDeriv k (g e) c‖ ≤ k.factorial * M / ρ ^ k := fun e k =>
    norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hρ0
      ((hd e).mono closure_ball_subset_closedBall).diffContOnCl
      fun z hz => hM e z (sphere_subset_closedBall hz)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 c (mem_closedBall_self hρ0.le))
  have hbd : ∀ (a : ℂ) (k : ℕ), ‖a‖ ≤ k.factorial * M / ρ ^ k → ∀ u ∈ ball c ρ',
      ‖(k.factorial : ℂ)⁻¹ • (u - c) ^ k • a‖ ≤ M * (ρ' / ρ) ^ k := by
    intro a k ha u hu
    rw [norm_smul, norm_smul, norm_pow, norm_inv, Complex.norm_natCast]
    calc (k.factorial : ℝ)⁻¹ * (‖u - c‖ ^ k * ‖a‖)
        ≤ (k.factorial : ℝ)⁻¹ * (ρ' ^ k * (k.factorial * M / ρ ^ k)) := by
          gcongr; exact (mem_ball_iff_norm.1 hu).le
      _ = _ := by rw [div_pow]; field_simp
  have hsum : Summable fun k : ℕ => M * (ρ' / ρ) ^ k :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hρ0).2 hρ)).mul_left M
  have hL' : ∀ k, ‖L k‖ ≤ k.factorial * M / ρ ^ k := fun k =>
    le_of_tendsto (hL k).norm (Eventually.of_forall fun e => hb1 e k)
  refine ⟨fun u => ∑' k : ℕ, (k.factorial : ℂ)⁻¹ • (u - c) ^ k • L k, ?_, fun u hu => ?_⟩
  · exact differentiableOn_tsum_of_summable_norm hsum (fun k => by fun_prop) isOpen_ball
      fun k u hu => hbd _ k (hL' k) u hu
  · have e1 : ∀ e, g e u = ∑' k : ℕ, (k.factorial : ℂ)⁻¹ • (u - c) ^ k • iteratedDeriv k (g e) c :=
      fun e => (taylorSeries_eq_on_ball ((hd e).mono ball_subset_closedBall)
        (ball_subset_ball hρ.le hu)).symm
    simp only [e1]
    exact tendsto_tsum_of_dominated_convergence hsum
      (fun k => ((hL k).const_smul _).const_smul _)
      (Eventually.of_forall fun e k => hbd _ k (hb1 e k) u hu)

lemma exists_lim {g : ℕ → ℂ → ℂ} {b C : ℝ} (hC : 0 ≤ C) (hb : 0 < b)
    (hd : ∀ e, DifferentiableOn ℂ (g e) {u | -b < u.re})
    (hM : ∀ e (u : ℂ), -b < u.re → ‖g e u‖ ≤ C * (1 + ‖u‖))
    (hl : ∀ u : ℂ, 3 ≤ u.re → ∃ l, Tendsto (fun e => g e u) atTop (𝓝 l)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {u | -b < u.re} ∧
      ∀ u : ℂ, -b < u.re → Tendsto (fun e => g e u) atTop (𝓝 (G u)) ∧ ‖G u‖ ≤ C * (1 + ‖u‖) := by
  have key : ∀ u : ℂ, -b < u.re → ∃ (F : ℂ → ℂ) (V : Set ℂ), IsOpen V ∧ u ∈ V ∧
      DifferentiableOn ℂ F V ∧ ∀ z ∈ V, Tendsto (fun e => g e z) atTop (𝓝 (F z)) := by
    intro u hu
    obtain ⟨η, hη⟩ : ∃ η, η = (u.re + b) / 4 := ⟨_, rfl⟩
    have hη0 : 0 < η := by rw [hη]; linarith
    obtain ⟨R, hR⟩ : ∃ R, R = 4 + |u.re| + b + u.im ^ 2 / η := ⟨_, rfl⟩
    have hq : 0 ≤ u.im ^ 2 / η := by positivity
    have hsub : closedBall (R : ℂ) (R + b - η) ⊆ {z : ℂ | -b < z.re} := by
      intro z hz
      have h1 := abs_re_le_norm (z - R)
      rw [mem_closedBall_iff_norm] at hz
      simp only [sub_re, ofReal_re] at h1
      have := (abs_le.1 (h1.trans hz)).1
      simp only [Set.mem_ofPred_eq]; linarith
    have := le_abs_self u.re
    have := abs_nonneg u.re
    have hu' : u ∈ ball (R : ℂ) (R + b - 2 * η) := by
      have hn : 0 ≤ R + b - 2 * η := by linarith
      rw [mem_ball_iff_norm, ← abs_norm, ← abs_of_nonneg hn, ← sq_lt_sq, Complex.sq_norm,
        normSq_apply]
      simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
      have : u.im ^ 2 = u.im ^ 2 / η * η := by field_simp
      nlinarith
    obtain ⟨F, hF, hF'⟩ := disk (g := g) (c := (R : ℂ)) (M := C * (1 + (|R| + (R + b - η))))
      (ρ := R + b - η) (ρ' := R + b - 2 * η) (by linarith) (by linarith) (by linarith)
      (fun e => (hd e).mono hsub)
      (fun e z hz => (hM e z (hsub hz)).trans (mul_le_mul_of_nonneg_left (by
        have := norm_le_norm_add_norm_sub' z (R : ℂ)
        rw [norm_real, Real.norm_eq_abs] at this
        rw [mem_closedBall_iff_norm] at hz
        linarith) hC))
      (fun z hz => hl z (by
        have h1 := abs_re_le_norm (z - R)
        rw [mem_sphere_iff_norm] at hz
        simp only [sub_re, ofReal_re, hz] at h1
        linarith [(abs_le.1 h1).1]))
    exact ⟨F, _, isOpen_ball, hu', hF, hF'⟩
  refine ⟨fun u => limUnder atTop fun e => g e u, fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨F, V, hV, huV, hF, hF'⟩ := key u hu
    refine (((hF u huV).differentiableAt (hV.mem_nhds huV)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hV.mem_nhds huV] with z hz using (hF' z hz).limUnder_eq
  · obtain ⟨F, V, hV, huV, hF, hF'⟩ := key u hu
    simp only [(hF' u huV).limUnder_eq]
    exact ⟨hF' u huV, le_of_tendsto (hF' u huV).norm (Eventually.of_forall fun e => hM e u hu)⟩

lemma lip {f : ℂ → ℂ} {b C : ℝ} (hC : 0 ≤ C) (hb : 0 < b) (hd : DifferentiableOn ℂ f {u | -b < u.re})
    (hM : ∀ u : ℂ, -b < u.re → ‖f u‖ ≤ C * (1 + ‖u‖)) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    |(f (s * I)).im - (f (t * I)).im| ≤ C * (2 + b / 2) / (b / 2) * |s - t| := by
  have ho : IsOpen {u : ℂ | -b < u.re} := isOpen_lt continuous_const continuous_re
  let K : Set ℂ := closedBall 0 1 ∩ {u | 0 ≤ u.re}
  have hK : Convex ℝ K := (convex_closedBall _ _).inter (convex_halfSpace_re_ge 0)
  have hm : ∀ r : ℝ, |r| ≤ 1 → (r : ℂ) * I ∈ K := fun r hr => by simp [K, hr]
  have hder : ∀ z ∈ K, ‖deriv f z‖ ≤ C * (2 + b / 2) / (b / 2) := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz.1
    have hsub : closedBall z (b / 2) ⊆ {u : ℂ | -b < u.re} := fun w hw => by
      rw [mem_closedBall_iff_norm] at hw
      have := (abs_le.1 ((abs_re_le_norm (w - z)).trans hw)).1
      have : 0 ≤ z.re := hz.2
      simp only [sub_re] at *
      simp only [Set.mem_ofPred_eq]; linarith
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith)
      ((hd.mono hsub).mono closure_ball_subset_closedBall).diffContOnCl fun w hw =>
      (hM w (hsub (sphere_subset_closedBall hw))).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have := norm_le_norm_add_norm_sub' w z
    rw [mem_sphere_iff_norm] at hw
    linarith
  have := hK.norm_image_sub_le_of_norm_deriv_le (fun z hz => hd.differentiableAt (ho.mem_nhds
    (by have : 0 ≤ z.re := hz.2; simp only [Set.mem_ofPred_eq]; linarith))) hder (hm t ht) (hm s hs)
  rw [← sub_im]
  refine (abs_im_le_norm _).trans (this.trans (le_of_eq ?_))
  rw [← sub_mul, norm_mul, norm_I, mul_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]

lemma count {ψ : ℝ → ℝ} {M x x' ε : ℝ} (hM : 0 ≤ M)
    (hψ : ∀ s t : ℝ, |s| ≤ 1 → |t| ≤ 1 → |ψ s - ψ t| ≤ M * |s - t|)
    (hx : 2 * M + 1 ≤ |x|) (hε0 : 0 ≤ ε) (hε : ε ≤ 1) :
    volume {t : ℝ | |t| ≤ 1 ∧ ∃ j : ℤ, |ψ t + x * t + x' - j * Real.pi| ≤ ε} ≤ ENNReal.ofReal (12 * ε) := by
  let φ : ℝ → ℝ := fun t => ψ t + x * t + x'
  obtain ⟨L, hL⟩ : ∃ L, L = |x| + M + ε := ⟨_, rfl⟩
  let J : Finset ℤ := Finset.Icc ⌈(φ 0 - L) / Real.pi⌉ ⌊(φ 0 + L) / Real.pi⌋
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * ε / (|x| - M) := ⟨_, rfl⟩
  have hxM : 0 < |x| - M := by linarith
  let Sj : ℤ → Set ℝ := fun j => {t : ℝ | |t| ≤ 1 ∧ |φ t - j * Real.pi| ≤ ε}
  have hsub : {t : ℝ | |t| ≤ 1 ∧ ∃ j : ℤ, |φ t - j * Real.pi| ≤ ε} ⊆ ⋃ j ∈ J, Sj j := by
    rintro t ⟨ht, j, hj⟩
    refine Set.mem_biUnion ?_ (show t ∈ Sj j from ⟨ht, hj⟩)
    have h1 := abs_le.1 ((hψ t 0 ht (by simp)).trans (mul_le_of_le_one_right hM (by simpa using ht)))
    have h2 := abs_le.1 ((abs_mul x t).le.trans (mul_le_of_le_one_right (abs_nonneg x) ht))
    have h3 := abs_le.1 hj
    simp only [φ] at h3
    simp only [J, Finset.coe_Icc, Set.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ Real.pi_pos,
      le_div_iff₀ Real.pi_pos, φ, mul_zero, add_zero, hL]
    constructor <;> linarith
  have hvol : ∀ j, volume (Sj j) ≤ ENNReal.ofReal (2 * w) := by
    intro j
    rcases (Sj j).eq_empty_or_nonempty with h | ⟨t₀, ht₀⟩
    · simp [h]
    refine (measure_mono (fun t ht => ?_)).trans_eq (Real.volume_closedBall t₀ w)
    have h1 : |φ t - φ t₀| ≤ 2 * ε := by
      have := abs_sub_le (φ t) (j * Real.pi) (φ t₀)
      rw [abs_sub_comm (j * Real.pi : ℝ)] at this
      linarith [ht.2, ht₀.2]
    have h2 : |x * (t - t₀)| ≤ |φ t - φ t₀| + |ψ t - ψ t₀| := by
      rw [show x * (t - t₀) = (φ t - φ t₀) - (ψ t - ψ t₀) by simp only [φ]; ring]
      exact abs_sub _ _
    have h3 := hψ t t₀ ht.1 ht₀.1
    rw [abs_mul] at h2
    rw [mem_closedBall, Real.dist_eq, hw, le_div_iff₀ hxM]
    linarith
  have hcard : (J.card : ℝ) ≤ 3 * (|x| - M) := by
    have h2 : (J.card : ℝ) ≤ 2 * L / Real.pi + 1 := by
      rw [Int.card_Icc]
      rcases le_or_gt (⌊(φ 0 + L) / Real.pi⌋ + 1 - ⌈(φ 0 - L) / Real.pi⌉) 0 with h | h
      · rw [Int.toNat_of_nonpos h, Nat.cast_zero]
        have : 0 ≤ L := by linarith
        positivity
      · have e : (((⌊(φ 0 + L) / Real.pi⌋ + 1 - ⌈(φ 0 - L) / Real.pi⌉).toNat : ℕ) : ℝ) =
            ((⌊(φ 0 + L) / Real.pi⌋ + 1 - ⌈(φ 0 - L) / Real.pi⌉ : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg h.le
        rw [e]; push_cast
        have := Int.floor_le ((φ 0 + L) / Real.pi)
        have := Int.le_ceil ((φ 0 - L) / Real.pi)
        have : 2 * L / Real.pi = (φ 0 + L) / Real.pi - (φ 0 - L) / Real.pi := by ring
        linarith
    have h3 : 2 * L / Real.pi ≤ 2 * L / 3 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (le_of_lt Real.pi_gt_three)
    linarith
  calc volume {t : ℝ | |t| ≤ 1 ∧ ∃ j : ℤ, |φ t - j * Real.pi| ≤ ε}
      ≤ ∑ j ∈ J, volume (Sj j) := (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ J.card • ENNReal.ofReal (2 * w) := Finset.sum_le_card_nsmul _ _ _ fun j _ => hvol j
    _ = ENNReal.ofReal (J.card * (2 * w)) := by
        rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hcard (by rw [hw]; positivity)).trans_eq ?_)
        rw [hw]; field_simp; ring

end ArtinGaloisProofs.e_limit
end
