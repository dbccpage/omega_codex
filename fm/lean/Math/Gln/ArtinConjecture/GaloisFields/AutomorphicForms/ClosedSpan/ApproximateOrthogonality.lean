import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.MetricSpace.HausdorffDistance
set_option autoImplicit false
open Filter Topology RCLike
open scoped InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.e_s3
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem near_orth (S : Submodule ℂ E) (x u : E) (hu : u ∈ S) (e : ℝ) (he : 0 ≤ e)
    (hxu : ‖x - u‖ ^ 2 ≤ Metric.infDist x (S : Set E) ^ 2 + e) :
    ∀ z ∈ closure (S : Set E), ‖⟪z, x - u⟫_ℂ‖ ≤ Real.sqrt e * ‖z‖ := by
  have hS : ∀ z ∈ S, ‖⟪z, x - u⟫_ℂ‖ ≤ Real.sqrt e * ‖z‖ := by
    intro z hz
    set c : ℂ := ⟪z, x - u⟫_ℂ with hc
    by_cases hz0 : ‖z‖ = 0
    · have := norm_inner_le_norm (𝕜 := ℂ) z (x - u)
      rw [hz0, zero_mul] at this
      rw [hz0, mul_zero]; exact this
    have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
    set t : ℂ := c / ((‖z‖ ^ 2 : ℝ) : ℂ) with ht
    have hmem : u + t • z ∈ S := S.add_mem hu (S.smul_mem t hz)
    have hd : Metric.infDist x (S : Set E) ≤ ‖x - (u + t • z)‖ := by
      have := Metric.infDist_le_dist_of_mem (x := x) hmem
      rwa [dist_eq_norm] at this
    have hd2 : Metric.infDist x (S : Set E) ^ 2 ≤ ‖(x - u) - t • z‖ ^ 2 := by
      rw [show x - (u + t • z) = (x - u) - t • z by abel] at hd
      exact pow_le_pow_left₀ Metric.infDist_nonneg hd 2
    have hexp : ‖(x - u) - t • z‖ ^ 2 = ‖x - u‖ ^ 2 - ‖c‖ ^ 2 / ‖z‖ ^ 2 := by
      rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul]
      have h1 : ⟪x - u, z⟫_ℂ = (starRingEnd ℂ) c := by rw [hc, inner_conj_symm]
      rw [h1, ht]
      have hz2 : (‖z‖ ^ 2 : ℝ) ≠ 0 := by positivity
      have hn : ‖c / ((‖z‖ ^ 2 : ℝ) : ℂ)‖ = ‖c‖ / ‖z‖ ^ 2 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [hn]
      have hre : re (c / ((‖z‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ) c) = ‖c‖ ^ 2 / ‖z‖ ^ 2 := by
        rw [div_mul_eq_mul_div, Complex.mul_conj, ← Complex.ofReal_div, RCLike.re_to_complex,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hre]
      field_simp
      ring
    have key : ‖c‖ ^ 2 / ‖z‖ ^ 2 ≤ e := by linarith
    have key2 : ‖c‖ ^ 2 ≤ e * ‖z‖ ^ 2 := by
      rwa [div_le_iff₀ (by positivity)] at key
    have : ‖c‖ ^ 2 ≤ (Real.sqrt e * ‖z‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt he]; exact key2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this
  intro z hz
  have hcl : IsClosed {z : E | ‖⟪z, x - u⟫_ℂ‖ ≤ Real.sqrt e * ‖z‖} :=
    isClosed_le (continuous_id.inner continuous_const).norm (continuous_const.mul continuous_norm)
  exact (closure_minimal (fun z hz => hS z hz) hcl) hz

theorem near_min (S : Submodule ℂ E) (x : E) (e : ℝ) (he : 0 < e) :
    ∃ u ∈ S, ‖x - u‖ ^ 2 ≤ Metric.infDist x (S : Set E) ^ 2 + e := by
  set d := Metric.infDist x (S : Set E)
  have hd : 0 ≤ d := Metric.infDist_nonneg
  have hlt : d < Real.sqrt (d ^ 2 + e) := by
    rw [show d = Real.sqrt (d ^ 2) from (Real.sqrt_sq hd).symm]
    rw [Real.sqrt_sq hd]
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  obtain ⟨u, hu, hdu⟩ := (Metric.infDist_lt_iff ⟨0, S.zero_mem⟩).1 hlt
  refine ⟨u, hu, ?_⟩
  rw [dist_eq_norm] at hdu
  have := pow_le_pow_left₀ (norm_nonneg _) hdu.le 2
  rwa [Real.sq_sqrt (by positivity)] at this

variable {W : Type*} [SeminormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem iso_span (A : Set E) (T : ℕ → E →ₗ[ℂ] W)
    (hiso : ∀ y ∈ A, ∀ y' ∈ A, ∀ᶠ i in atTop, ⟪T i y, T i y'⟫_ℂ = ⟪y, y'⟫_ℂ) :
    ∀ u ∈ Submodule.span ℂ A, ∀ u' ∈ Submodule.span ℂ A, ∀ᶠ i in atTop, ⟪T i u, T i u'⟫_ℂ = ⟪u, u'⟫_ℂ := by
  have h1 : ∀ y ∈ A, ∀ u' ∈ Submodule.span ℂ A, ∀ᶠ i in atTop, ⟪T i y, T i u'⟫_ℂ = ⟪y, u'⟫_ℂ := by
    intro y hy u' hu'
    induction hu' using Submodule.span_induction with
    | mem z hz => exact hiso y hy z hz
    | zero => exact Eventually.of_forall (fun i => by simp)
    | add a b _ _ ha hb => filter_upwards [ha, hb] with i h1 h2; simp [inner_add_right, h1, h2]
    | smul c a _ ha => filter_upwards [ha] with i h1; simp [inner_smul_right, h1]
  intro u hu u' hu'
  induction hu using Submodule.span_induction with
  | mem z hz => exact h1 z hz u' hu'
  | zero => exact Eventually.of_forall (fun i => by simp)
  | add a b _ _ ha hb => filter_upwards [ha, hb] with i h1 h2; simp [inner_add_left, h1, h2]
  | smul c a _ ha => filter_upwards [ha] with i h1; simp [inner_smul_left, h1]

theorem inner_approx (p q p' q' : E) : ‖⟪p, q⟫_ℂ - ⟪p', q'⟫_ℂ‖ ≤ ‖p - p'‖ * ‖q‖ + ‖p'‖ * ‖q - q'‖ := by
  have : ⟪p, q⟫_ℂ - ⟪p', q'⟫_ℂ = ⟪p - p', q⟫_ℂ + ⟪p', q - q'⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [this]
  exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))

theorem iso_closure (A : Set E) (T : ℕ → E →ₗ[ℂ] W) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ i y, ‖T i y‖ ≤ M * ‖y‖)
    (hiso : ∀ y ∈ A, ∀ y' ∈ A, ∀ᶠ i in atTop, ⟪T i y, T i y'⟫_ℂ = ⟪y, y'⟫_ℂ)
    (a b : E) (ha : a ∈ closure (Submodule.span ℂ A : Set E)) (hb : b ∈ closure (Submodule.span ℂ A : Set E)) :
    Tendsto (fun i => ⟪T i a, T i b⟫_ℂ) atTop (𝓝 ⟪a, b⟫_ℂ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set R := ‖a‖ + ‖b‖ + 1 with hR
  have hRpos : 0 < R := by positivity
  set δ := min 1 (ε / (2 * (M ^ 2 + 1) * R)) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * ((M ^ 2 + 1) * R) ≤ ε / 2 := by
    have : δ ≤ ε / (2 * (M ^ 2 + 1) * R) := min_le_right _ _
    calc δ * ((M ^ 2 + 1) * R) ≤ ε / (2 * (M ^ 2 + 1) * R) * ((M ^ 2 + 1) * R) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = ε / 2 := by field_simp
  obtain ⟨a', ha', haa⟩ := Metric.mem_closure_iff.1 ha δ hδpos
  obtain ⟨b', hb', hbb⟩ := Metric.mem_closure_iff.1 hb δ hδpos
  rw [dist_eq_norm] at haa hbb
  filter_upwards [iso_span A T hiso a' ha' b' hb'] with i hi
  rw [dist_eq_norm]
  have e1 := inner_approx (T i a) (T i b) (T i a') (T i b')
  have e2 := inner_approx a' b' a b
  rw [hi] at e1
  have hTa : ‖T i a - T i a'‖ ≤ M * δ := by
    rw [← map_sub]; exact (hT i _).trans (mul_le_mul_of_nonneg_left haa.le hM)
  have hTb : ‖T i b - T i b'‖ ≤ M * δ := by
    rw [← map_sub]; exact (hT i _).trans (mul_le_mul_of_nonneg_left hbb.le hM)
  have hTb0 : ‖T i b‖ ≤ M * ‖b‖ := hT i b
  have ha'n : ‖a'‖ ≤ ‖a‖ + δ := by
    have := norm_sub_norm_le a' a; rw [norm_sub_rev] at haa; linarith
  have hb'n : ‖b'‖ ≤ ‖b‖ + δ := by
    have := norm_sub_norm_le b' b; rw [norm_sub_rev] at hbb; linarith
  have hTa' : ‖T i a'‖ ≤ M * (‖a‖ + δ) := (hT i a').trans (mul_le_mul_of_nonneg_left ha'n hM)
  have hab1 : ‖a' - a‖ ≤ δ := by rw [norm_sub_rev]; exact haa.le
  have hbb1 : ‖b' - b‖ ≤ δ := by rw [norm_sub_rev]; exact hbb.le
  have t1 : ‖⟪T i a, T i b⟫_ℂ - ⟪a', b'⟫_ℂ‖ ≤ M * δ * (M * ‖b‖) + M * (‖a‖ + δ) * (M * δ) := by
    refine e1.trans (add_le_add ?_ ?_)
    · exact mul_le_mul hTa hTb0 (norm_nonneg _) (by positivity)
    · exact mul_le_mul hTa' hTb (norm_nonneg _) (by positivity)
  have t2 : ‖⟪a', b'⟫_ℂ - ⟪a, b⟫_ℂ‖ ≤ δ * (‖b‖ + δ) + ‖a‖ * δ := by
    refine e2.trans (add_le_add ?_ ?_)
    · exact mul_le_mul hab1 hb'n (norm_nonneg _) hδpos.le
    · exact mul_le_mul_of_nonneg_left hbb1 (norm_nonneg _)
  have tot : ‖⟪T i a, T i b⟫_ℂ - ⟪a, b⟫_ℂ‖ ≤ ‖⟪T i a, T i b⟫_ℂ - ⟪a', b'⟫_ℂ‖ + ‖⟪a', b'⟫_ℂ - ⟪a, b⟫_ℂ‖ := by
    have := norm_add_le (⟪T i a, T i b⟫_ℂ - ⟪a', b'⟫_ℂ) (⟪a', b'⟫_ℂ - ⟪a, b⟫_ℂ)
    simpa using this
  have hna := norm_nonneg a
  have hnb := norm_nonneg b
  have : M * δ * (M * ‖b‖) + M * (‖a‖ + δ) * (M * δ) + (δ * (‖b‖ + δ) + ‖a‖ * δ) ≤ δ * ((M ^ 2 + 1) * R) := by
    rw [hR]
    have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
    nlinarith [mul_nonneg hδpos.le hM2, mul_nonneg (mul_nonneg hδpos.le hM2) hna,
      mul_nonneg (mul_nonneg hδpos.le hM2) hnb, mul_nonneg hδpos.le hna, mul_nonneg hδpos.le hnb]
  linarith

theorem stage1 (x : E) (hx : ‖x‖ = 1) (A : Set E) (T : ℕ → E →ₗ[ℂ] W) (S : ℕ → W →ₗ[ℂ] E) (M : ℝ)
    (hM : 0 ≤ M) (hS : ∀ i w, ‖S i w‖ ≤ M * ‖w‖) (hadj : ∀ i y w, ⟪T i y, w⟫_ℂ = ⟪y, S i w⟫_ℂ)
    (hiso : ∀ y ∈ A, ∀ y' ∈ A, ∀ᶠ i in atTop, ⟪T i y, T i y'⟫_ℂ = ⟪y, y'⟫_ℂ)
    (π : ℕ → W) (hπ : ∀ i, ‖π i‖ = 1) (hn : ∀ i, 1 ≤ re ⟪π i, T i x⟫_ℂ)
    (h1 : ∀ i, S i (π i) ∈ closure (Submodule.span ℂ A : Set E)) :
    x ∈ closure (Submodule.span ℂ A : Set E) := by
  set V := Submodule.span ℂ A
  by_contra hcl
  set d := Metric.infDist x (V : Set E) with hd
  have hd0 : d ≠ 0 := fun h => hcl ((Metric.mem_closure_iff_infDist_zero ⟨0, V.zero_mem⟩).2 h)
  have hdpos : 0 < d := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hd0)
  have hd1 : d ≤ 1 := by
    have := Metric.infDist_le_dist_of_mem (x := x) V.zero_mem
    rwa [dist_zero_right, hx] at this
  set s := d ^ 2 / (4 * (M + 1)) with hs
  have hspos : 0 < s := by positivity
  obtain ⟨u, hu, hxu⟩ := near_min V x (s ^ 2) (by positivity)
  have horth := near_orth V x u hu (s ^ 2) (by positivity) hxu
  rw [Real.sqrt_sq hspos.le] at horth
  obtain ⟨i, hi⟩ := (iso_span A T hiso u hu u hu).exists
  have hTu : ‖T i u‖ = ‖u‖ := by
    have h := congrArg re hi
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  have hsplit : ⟪π i, T i x⟫_ℂ = ⟪π i, T i u⟫_ℂ + ⟪S i (π i), x - u⟫_ℂ := by
    have : ⟪π i, T i (x - u)⟫_ℂ = ⟪S i (π i), x - u⟫_ℂ := by
      rw [← inner_conj_symm, hadj, inner_conj_symm]
    rw [← this, ← inner_add_right, ← map_add, add_sub_cancel]
  have b1 : ‖⟪π i, T i u⟫_ℂ‖ ≤ ‖u‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) (π i) (T i u); rwa [hπ, one_mul, hTu] at this
  have b2 : ‖⟪S i (π i), x - u⟫_ℂ‖ ≤ s * M := by
    have := horth _ (h1 i)
    have h' := hS i (π i); rw [hπ, mul_one] at h'
    exact this.trans (mul_le_mul_of_nonneg_left h' hspos.le)
  have hlow : 1 ≤ ‖u‖ + s * M := by
    have := hn i
    rw [hsplit, map_add] at this
    have := re_le_norm (⟪π i, T i u⟫_ℂ)
    have := re_le_norm (⟪S i (π i), x - u⟫_ℂ)
    linarith
  have b3 : ‖⟪u, x - u⟫_ℂ‖ ≤ s * ‖u‖ := horth u (subset_closure hu)
  have hxd : d ≤ ‖x - u‖ := by
    have := Metric.infDist_le_dist_of_mem (x := x) hu; rwa [dist_eq_norm] at this
  have hsq : ‖x‖ ^ 2 = ‖u‖ ^ 2 + 2 * re ⟪u, x - u⟫_ℂ + ‖x - u‖ ^ 2 := by
    rw [← @norm_add_sq ℂ, add_sub_cancel]
  have hre : -(s * ‖u‖) ≤ re ⟪u, x - u⟫_ℂ := by
    have := neg_le_of_abs_le (abs_re_le_norm (⟪u, x - u⟫_ℂ)); linarith
  have hd2 : d ^ 2 ≤ ‖x - u‖ ^ 2 := pow_le_pow_left₀ hdpos.le hxd 2
  rw [hx] at hsq
  have hM1 : 0 < M + 1 := by linarith
  have hsM : s * (M + 1) = d ^ 2 / 4 := by rw [hs]; field_simp
  have hs1 : s ≤ d ^ 2 / 4 := by
    have : s * 1 ≤ s * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hspos.le
    linarith
  set a := ‖u‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hA : 0 ≤ a - s := by nlinarith
  have key : (1 - s * (M + 1)) ^ 2 ≤ (a - s) ^ 2 := by
    have : 1 - s * (M + 1) ≤ a - s := by nlinarith
    have h0 : 0 ≤ 1 - s * (M + 1) := by rw [hsM]; nlinarith
    exact pow_le_pow_left₀ h0 this 2
  have key2 : (a - s) ^ 2 ≤ 1 - d ^ 2 + s ^ 2 := by nlinarith
  rw [hsM] at key
  have hd4 : d ^ 4 ≤ d ^ 2 := by nlinarith
  nlinarith

theorem stage1b (x : E) (hx : ‖x‖ = 1) (A : Set E) (T : ℕ → E →ₗ[ℂ] W) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ i y, ‖T i y‖ ≤ M * ‖y‖)
    (hiso : ∀ y ∈ A, ∀ y' ∈ A, ∀ᶠ i in atTop, ⟪T i y, T i y'⟫_ℂ = ⟪y, y'⟫_ℂ)
    (hxA : x ∈ closure (Submodule.span ℂ A : Set E)) (hint : ∀ i, ∃ N : ℤ, ‖T i x‖ ^ 2 = N) :
    ∀ᶠ i in atTop, ‖T i x‖ = 1 := by
  have ht := iso_closure A T M hM hT hiso x x hxA hxA
  have ht2 : Tendsto (fun i => ‖T i x‖ ^ 2) atTop (𝓝 1) := by
    have := (RCLike.continuous_re.tendsto _).comp ht
    simp only [Function.comp_def, inner_self_eq_norm_sq, hx, one_pow] at this
    exact this
  have hev := ht2.eventually (Ioo_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 3 / 2 by norm_num))
  filter_upwards [hev] with i hi
  obtain ⟨N, hN⟩ := hint i
  rw [hN] at hi
  have hN1 : N = 1 := by
    have a1 : (0 : ℝ) < N := by linarith [hi.1]
    have a2 : (N : ℝ) < 2 := by linarith [hi.2]
    have b1 : 0 < N := by exact_mod_cast a1
    have b2 : N < 2 := by exact_mod_cast a2
    omega
  rw [hN1, Int.cast_one] at hN
  have := (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (hN.trans (one_pow 2).symm)
  exact this

theorem weak_ind (x : E) (π : W) (T : E →ₗ[ℂ] W) (hπ : ‖π‖ = 1) (hTx : ‖T x‖ = 1)
    (hn : 1 ≤ re ⟪π, T x⟫_ℂ) : ‖T x - π‖ = 0 := by
  have h1 : re ⟪π, T x⟫_ℂ ≤ 1 := by
    have := (re_le_norm (⟪π, T x⟫_ℂ)).trans (norm_inner_le_norm (𝕜 := ℂ) π (T x))
    rwa [hπ, hTx, one_mul] at this
  have h2 : ‖T x - π‖ ^ 2 = 0 := by
    rw [@norm_sub_sq ℂ, hπ, hTx, inner_re_symm]
    have : re ⟪π, T x⟫_ℂ = 1 := le_antisymm h1 hn
    rw [this]; norm_num
  exact pow_eq_zero_iff two_ne_zero |>.1 h2

theorem stage2 (x : E) (hx : ‖x‖ = 1) (G A : Set E) (hGA : G ⊆ A) (T : ℕ → E →ₗ[ℂ] W)
    (S : ℕ → W →ₗ[ℂ] E) (M : ℝ) (hM : 0 ≤ M) (hT : ∀ i y, ‖T i y‖ ≤ M * ‖y‖)
    (hS : ∀ i w, ‖S i w‖ ≤ M * ‖w‖) (hadj : ∀ i y w, ⟪T i y, w⟫_ℂ = ⟪y, S i w⟫_ℂ)
    (hiso : ∀ y ∈ A, ∀ y' ∈ A, ∀ᶠ i in atTop, ⟪T i y, T i y'⟫_ℂ = ⟪y, y'⟫_ℂ)
    (π : ℕ → W) (hπ : ∀ i, ‖π i‖ = 1) (hxA : x ∈ closure (Submodule.span ℂ A : Set E))
    (hw : ∀ᶠ i in atTop, ‖T i x - π i‖ = 0)
    (h2 : ∀ i, ‖T i x - π i‖ = 0 → S i (π i) ∈ closure (Submodule.span ℂ G : Set E)) :
    x ∈ closure (Submodule.span ℂ G : Set E) := by
  set V := Submodule.span ℂ G
  have hVA : V ≤ Submodule.span ℂ A := Submodule.span_mono hGA
  by_contra hcl
  set d := Metric.infDist x (V : Set E) with hd
  have hd0 : d ≠ 0 := fun h => hcl ((Metric.mem_closure_iff_infDist_zero ⟨0, V.zero_mem⟩).2 h)
  have hdpos : 0 < d := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hd0)
  have hd1 : d ≤ 1 := by
    have := Metric.infDist_le_dist_of_mem (x := x) V.zero_mem
    rwa [dist_zero_right, hx] at this
  set s := d ^ 2 / (2 * (M + 3)) with hs
  have hspos : 0 < s := by positivity
  obtain ⟨u, hu, hxu⟩ := near_min V x (s ^ 2) (by positivity)
  have horth := near_orth V x u hu (s ^ 2) (by positivity) hxu
  rw [Real.sqrt_sq hspos.le] at horth
  have huA : u ∈ closure (Submodule.span ℂ A : Set E) := subset_closure (hVA hu)
  have hwA : x - u ∈ closure (Submodule.span ℂ A : Set E) := by
    have := (Submodule.span ℂ A).topologicalClosure.sub_mem hxA huA
    exact this
  have ht := iso_closure A T M hM hT hiso x (x - u) hxA hwA
  have hev : ∀ᶠ i in atTop, ‖⟪T i x, T i (x - u)⟫_ℂ‖ ≤ s * M := by
    filter_upwards [hw] with i hi
    have hz := horth _ (h2 i hi)
    have e1 : ⟪S i (π i), x - u⟫_ℂ = ⟪π i, T i (x - u)⟫_ℂ := by
      rw [← inner_conj_symm, ← hadj, inner_conj_symm]
    have e2 : ⟪π i, T i (x - u)⟫_ℂ = ⟪T i x, T i (x - u)⟫_ℂ := by
      have h0 : ⟪π i - T i x, T i (x - u)⟫_ℂ = 0 := by
        have := norm_inner_le_norm (𝕜 := ℂ) (π i - T i x) (T i (x - u))
        rw [norm_sub_rev, hi, zero_mul] at this
        exact norm_le_zero_iff.1 this
      rw [inner_sub_left, sub_eq_zero] at h0; exact h0
    rw [← e2, ← e1]
    have h' := hS i (π i); rw [hπ, mul_one] at h'
    exact hz.trans (mul_le_mul_of_nonneg_left h' hspos.le)
  have hlim : ‖⟪x, x - u⟫_ℂ‖ ≤ s * M :=
    le_of_tendsto ((continuous_norm.tendsto _).comp ht) hev
  have b3 : ‖⟪u, x - u⟫_ℂ‖ ≤ s * ‖u‖ := horth u (subset_closure hu)
  have hxd : d ≤ ‖x - u‖ := by
    have := Metric.infDist_le_dist_of_mem (x := x) hu; rwa [dist_eq_norm] at this
  have hd2 : d ^ 2 ≤ ‖x - u‖ ^ 2 := pow_le_pow_left₀ hdpos.le hxd 2
  have hsplit : ⟪x, x - u⟫_ℂ = ⟪x - u, x - u⟫_ℂ + ⟪u, x - u⟫_ℂ := by
    rw [← inner_add_left, sub_add_cancel]
  have hre : re ⟪x, x - u⟫_ℂ = ‖x - u‖ ^ 2 + re ⟪u, x - u⟫_ℂ := by
    rw [hsplit, map_add, inner_self_eq_norm_sq]
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by positivity)]; nlinarith
  have hxu2 : ‖x - u‖ ≤ 2 := by
    have : ‖x - u‖ ^ 2 ≤ 2 ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 this
  have hu3 : ‖u‖ ≤ 3 := by
    have := norm_sub_norm_le u x
    rw [norm_sub_rev] at this
    linarith
  have r1 := re_le_norm (⟪x, x - u⟫_ℂ)
  have r2 := neg_le_of_abs_le (abs_re_le_norm (⟪u, x - u⟫_ℂ))
  have hsM : s * (M + 3) = d ^ 2 / 2 := by rw [hs]; field_simp
  have : d ^ 2 ≤ s * M + s * 3 := by nlinarith [norm_nonneg u]
  nlinarith

theorem core (x : E) (hx : ‖x‖ = 1) (G A : Set E) (hGA : G ⊆ A) (T : ℕ → E →ₗ[ℂ] W)
    (S : ℕ → W →ₗ[ℂ] E) (M : ℝ) (hM : 0 ≤ M) (hT : ∀ i y, ‖T i y‖ ≤ M * ‖y‖)
    (hS : ∀ i w, ‖S i w‖ ≤ M * ‖w‖) (hadj : ∀ i y w, ⟪T i y, w⟫_ℂ = ⟪y, S i w⟫_ℂ)
    (hiso : ∀ y ∈ A, ∀ y' ∈ A, ∀ᶠ i in atTop, ⟪T i y, T i y'⟫_ℂ = ⟪y, y'⟫_ℂ)
    (π : ℕ → W) (hπ : ∀ i, ‖π i‖ = 1) (hn : ∀ i, 1 ≤ re ⟪π i, T i x⟫_ℂ)
    (hint : ∀ i, ∃ N : ℤ, ‖T i x‖ ^ 2 = N)
    (h1 : ∀ i, S i (π i) ∈ closure (Submodule.span ℂ A : Set E))
    (h2 : ∀ i, ‖T i x - π i‖ = 0 → S i (π i) ∈ closure (Submodule.span ℂ G : Set E)) :
    x ∈ closure (Submodule.span ℂ G : Set E) := by
  have hxA := stage1 x hx A T S M hM hS hadj hiso π hπ hn h1
  have hTx := stage1b x hx A T M hM hT hiso hxA hint
  have hw : ∀ᶠ i in atTop, ‖T i x - π i‖ = 0 := by
    filter_upwards [hTx] with i hi using weak_ind x (π i) (T i) (hπ i) hi (hn i)
  exact stage2 x hx G A hGA T S M hM hT hS hadj hiso π hπ hxA hw h2

end ArtinGaloisProofs.e_s3
