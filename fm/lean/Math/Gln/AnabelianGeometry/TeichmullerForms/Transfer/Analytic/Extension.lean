import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Poles
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.PolydiscLifting
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.HormanderEstimate
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.MeanValue

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff

namespace Interpolation
variable {d : ℕ} {M : RiemannDomain d}

structure HasMass (G : M → ℝ) (A : ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ G p
  integrable : Integrable G
  integral_le : ∫ p, G p ≤ A * volume.real (ball (0 : Fin d → ℂ) 1)

theorem HasMass.sq_le {G : M → ℝ} {A c R : ℝ} (hG : HasMass G A) {s : (Fin d → ℂ) → M} {x : Fin d → ℂ}
    (hs : IsSection s (ball x R)) (hR : 0 < R) {f : M → ℂ} (hf : ∀ p, SmoothAt ℂ f p) (hc : 0 ≤ c)
    (h : ∀ y ∈ ball x R, ‖f (s y)‖ ^ 2 ≤ c * G (s y)) : ‖f (s x)‖ ^ 2 ≤ c * A / R ^ (d * 2) := by
  have h1 := sq_mul_volume_le_lintegral (g := fun y => f (s y)) (differentiableOn_const (s := ball x R) 1)
    (fun y hy _ => ((hs.smoothAt_iff hy).1 (hf _)).differentiableAt (by simp)) one_ne_zero
  have h0 p : 0 ≤ c * G p := mul_nonneg hc (hG.nonneg p)
  have h2 : ‖f (s x)‖ₑ ^ 2 * volume (ball x R) ≤ .ofReal (∫ p, c * G p) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hG.integrable.const_mul c) (.of_forall h0)]
    refine (h1.trans (lintegral_mono_set inter_subset_left)).trans (le_trans ?_ (setLIntegral_le_lintegral (s '' ball x R) _))
    rw [hs.lintegral_image]
    exact setLIntegral_mono' measurableSet_ball fun y hy => by simpa using ENNReal.ofReal_le_ofReal (h y hy)
  have h3 := ENNReal.toReal_le_of_le_ofReal (integral_nonneg h0) h2
  rw [Measure.addHaar_ball_of_pos _ _ hR, integral_const_mul] at h3
  have hV : 0 < volume.real (ball (0 : Fin d → ℂ) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ hV
  simpa [Module.finrank_pi_fintype, hR.le, mul_assoc, Measure.real] using
    h3.trans (mul_le_mul_of_nonneg_left hG.integral_le hc)

theorem exists_cutoff (d : ℕ) : ∃ L : ℝ, ∀ (M : RiemannDomain d) (s : (Fin d → ℂ) → M) x, ∀ u > 0,
    IsSection s (ball x u⁻¹) → ∃ χ : M → ℂ, (∀ p, SmoothAt ℝ χ p) ∧ tsupport χ ⊆ s '' ball x u⁻¹ ∧
      ∀ y ∈ ball x u⁻¹, ‖χ (s y)‖ ≤ 1 ∧ (u * dist y x < 1 / 4 → χ =ᶠ[𝓝 (s y)] fun _ => 1) ∧
        ∀ ξ, ‖delBar χ (s y) ξ‖ ≤ L * u * ‖ξ‖ := by
  let b : ContDiffBump (0 : Fin d → ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport b.hasCompactSupport (b.contDiff (n := 1)) (by simp)
  refine ⟨L, fun M s x u hu hs => ?_⟩
  let G y : ℂ := b (u • (y - x))
  have hG : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (by fun_prop))
  have hd y : dist (u • (y - x)) 0 = u * dist y x := by simp [norm_smul, abs_of_pos hu, dist_eq_norm]
  have h1 : tsupport G ⊆ closedBall x (u⁻¹ * (1 / 2)) := closure_minimal (fun y hy => by
    rw [mem_closedBall, le_inv_mul_iff₀ hu, ← hd]
    exact le_of_not_ge fun h => hy (by simp [G, b.zero_of_le_dist h])) isClosed_closedBall
  have h2 : HasCompactSupport G := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h1
  have h3 := h1.trans (closedBall_subset_ball (mul_lt_of_lt_one_right (inv_pos.2 hu) (by norm_num)))
  refine ⟨_, hs.smoothAt_indicator hG h2 h3, (hs.tsupport_indicator_subset h2 h3).trans (image_mono h3), fun y hy => ?_⟩
  have he : ((s '' ball x u⁻¹).indicator fun q => G (M.proj q)) =ᶠ[𝓝 (s y)] fun q => G (M.proj q) :=
    eventually_of_mem (hs.isOpen_image.mem_nhds ⟨y, hy, rfl⟩) fun q hq => indicator_of_mem hq _
  refine ⟨?_, fun h => he.trans ?_, fun ξ => ?_⟩
  · rw [he.eq_of_nhds]
    simpa [G, abs_of_nonneg b.nonneg] using b.le_one
  · have hc : Continuous fun q => u * dist (M.proj q) x := by fun_prop
    filter_upwards [(hc.tendsto (s y)).eventually_le_const (u := 1 / 4) (by rwa [hs.proj_eq y hy])] with q hq
    simp [G, b.one_of_mem_closedBall ((hd _).trans_le hq)]
  · have h4 y : ‖fderiv ℝ G y‖ ≤ L * u := norm_fderiv_le_of_lip' ℝ (by positivity) <| .of_forall fun y' => by
      simp only [G, ← Complex.ofReal_sub, Complex.norm_real]
      refine (hL.norm_sub_le _ _).trans_eq ?_
      rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg hu.le, mul_assoc]
    have h5 ξ : ‖diff (fun q => G (M.proj q)) (s y) ξ‖ ≤ L * u * ‖ξ‖ := by
      rw [diff_comp ξ smoothAt_proj (hG.differentiable (by simp) _).hasFDerivAt, diff_proj]
      exact ContinuousLinearMap.le_of_opNorm_le _ (h4 _) ξ
    grw [delBar_congr ξ he, delBar, norm_div, norm_add_le, norm_mul, h5, h5]
    simp [norm_smul]

theorem exists_correction (d : ℕ) {B : ℝ} (hB : 0 ≤ B) : ∃ A > 0, ∀ M : RiemannDomain d, M.IsPseudoconvex →
    ∀ (S : Finset M) (U φ : M → ℝ) (σ : M → (Fin d → ℂ) → M) (a : M → ℂ), (∀ z, 1 ≤ U z) →
    (∀ p, SmoothPshAt φ p) → (∀ z, IsSection (σ z) (ball (M.proj z) (U z)⁻¹)) → ∑ z ∈ S, ‖a z‖ ^ 2 ≤ 1 →
    (∀ z ∈ S, ∀ z' ∈ S, ∀ p ∈ σ z '' ball (M.proj z) (U z)⁻¹, p ∈ σ z' '' ball (M.proj z') (U z')⁻¹ → z = z') →
    (∀ z ∈ S, ∀ y ∈ ball (M.proj z) (U z)⁻¹, 1 / 4 ≤ U z * dist y (M.proj z) →
      ∀ ξ, U z ^ 2 * ‖ξ‖ ^ 2 ≤ B * Real.exp (φ (σ z y)) * levi φ (σ z y) ξ) →
    ∃ (h : M → ℂ) (G : M → ℝ), (∀ p, SmoothAt ℂ h p) ∧ HasMass G A ∧
      (∀ p, ‖h p‖ ^ 2 ≤ 2 * (1 + Real.exp (φ p)) * G p) ∧ ∀ z ∈ S, ∀ y ∈ ball (M.proj z) (U z)⁻¹,
        U z * dist y (M.proj z) < 1 / 4 → ‖h (σ z y) - a z‖ ^ 2 ≤ Real.exp (φ (σ z y)) * G (σ z y) := by
  obtain ⟨L, hL⟩ := exists_cutoff d
  refine ⟨L ^ 2 * B + 1, by positivity, fun M hM S U φ σ a hU hφ hσ ha hd hb => ?_⟩
  choose χ hχ hsupp hχ1 hχe hχd using fun z => hL M _ _ _ (one_pos.trans_le (hU z)) (hσ z)
  let D z := σ z '' ball (M.proj z) (U z)⁻¹
  let v p := ∑ z ∈ S, a z * χ z p
  let m p := ∑ z ∈ S, (D z).indicator (fun _ => ‖a z‖ ^ 2) p
  have hD z : MeasurableSet (D z) := (hσ z).isOpen_image.measurableSet
  have hvol z : volume (D z) ≤ volume (ball (0 : Fin d → ℂ) 1) := by
    rw [(hσ z).volume_image, Measure.addHaar_ball_center]
    exact measure_mono (ball_subset_ball (inv_le_one_of_one_le₀ (hU z)))
  have hi z : Integrable ((D z).indicator fun _ => ‖a z‖ ^ 2) :=
    (integrableOn_const ((hvol z).trans_lt measure_ball_lt_top).ne).integrable_indicator (hD z)
  have h0 z p : 0 ≤ (D z).indicator (fun _ => ‖a z‖ ^ 2) p := indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hm : HasMass m 1 := by
    refine ⟨fun p => Finset.sum_nonneg fun z _ => h0 z p, integrable_finsetSum _ fun z _ => hi z, ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha measureReal_nonneg)
    rw [integral_finsetSum _ fun z _ => hi z, Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [integral_indicator_const _ (hD z), smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono measure_ball_lt_top.ne (hvol z)) (sq_nonneg _)
  have hv : ∀ z ∈ S, ∀ p ∈ D z, v =ᶠ[𝓝 p] fun q => a z * χ z q := fun z hz p hp =>
    eventually_of_mem ((hσ z).isOpen_image.mem_nhds hp) fun q hq => Finset.sum_eq_single_of_mem z hz
      fun z' hz' hne => by
        rw [image_eq_zero_of_notMem_tsupport (f := χ z') fun h => hne (hd z' hz' z hz q (hsupp z' h) hq), mul_zero]
  have key p : ‖v p‖ ^ 2 ≤ m p ∧ ∀ ξ, ‖delBar v p ξ‖ ^ 2 ≤ L ^ 2 * B * m p * Real.exp (φ p) * levi φ p ξ := by
    have hmp := hm.nonneg p
    have hconst (c : ℂ) (h : v =ᶠ[𝓝 p] fun _ => c) ξ :
        ‖delBar v p ξ‖ ^ 2 ≤ L ^ 2 * B * m p * Real.exp (φ p) * levi φ p ξ := by
      rw [((smoothAt_const c).congr h).delBar_eq_zero, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (by positivity) ((hφ p).nonneg ξ)
    by_cases h : ∃ z ∈ S, p ∈ D z
    · obtain ⟨z, hz, hp⟩ := h
      have he := hv z hz p hp
      have hmz : ‖a z‖ ^ 2 ≤ m p := (indicator_of_mem hp _).ge.trans (Finset.single_le_sum (fun z _ => h0 z p) hz)
      obtain ⟨y, hy, rfl⟩ := hp
      refine ⟨by grw [he.eq_of_nhds, norm_mul, hχ1 z y hy, mul_one, hmz], fun ξ => ?_⟩
      rcases lt_or_ge (U z * dist y (M.proj z)) (1 / 4) with h | h
      · exact hconst _ (he.trans ((hχe z y hy h).fun_comp (a z * ·))) ξ
      grw [delBar_congr ξ he, delBar_mul ξ (smoothAt_const _) (hχ z _), (smoothAt_const (a z)).delBar_eq_zero,
        mul_zero, add_zero, norm_mul, hχd z y hy ξ, mul_pow, hmz]
      linarith [mul_le_mul_of_nonneg_left (hb z hz y hy h ξ) (mul_nonneg (sq_nonneg L) hmp)]
    · have he : v =ᶠ[𝓝 p] fun _ => 0 := ((eventually_all_finset S).2 fun z hz =>
        notMem_tsupport_iff_eventuallyEq.1 fun h' => h ⟨z, hz, hsupp z h'⟩).mono fun q hq =>
          Finset.sum_eq_zero fun z hz => by simp [hq z hz]
      exact ⟨by simpa [he.eq_of_nhds], hconst _ he⟩
  obtain ⟨h, hh, hint, hle⟩ := hormander_estimate (v := v) (a := fun p => L ^ 2 * B * m p * Real.exp (φ p)) hM hφ
    (fun p => .sum fun z _ => (smoothAt_const _).mul (hχ z p)) (fun p => by have := hm.nonneg p; positivity)
    (by simpa using hm.integrable.const_mul (L ^ 2 * B)) fun p => (key p).2
  simp only [mul_div_cancel_right₀ _ (Real.exp_ne_zero _), integral_const_mul] at hle
  have hG p : ‖h p - v p‖ ^ 2 ≤ Real.exp (φ p) * (‖v p - h p‖ ^ 2 / Real.exp (φ p) + m p) := by
    grw [← hm.nonneg p, add_zero, mul_div_cancel₀ _ (Real.exp_ne_zero _), norm_sub_rev]
  refine ⟨h, fun p => ‖v p - h p‖ ^ 2 / Real.exp (φ p) + m p, hh,
    ⟨fun p => add_nonneg (by positivity) (hm.nonneg p), hint.add hm.integrable, ?_⟩, fun p => ?_, fun z hz y hy h' => ?_⟩
  · grw [integral_add hint hm.integrable, hle, hm.integral_le]
    linarith
  · grw [norm_le_norm_add_norm_sub' (h p) (v p), add_sq_le]
    linarith [hG p, (key p).1, show 0 ≤ ‖v p - h p‖ ^ 2 / Real.exp (φ p) by positivity]
  · refine le_of_eq_of_le ?_ (hG _)
    simp only [(hv z hz _ ⟨y, hy, rfl⟩).eq_of_nhds, (hχe z y hy h').eq_of_nhds, mul_one]

variable {J : Type} [Fintype J] {t : M → J → ℂ} {U : M → ℝ} {ρ r : ℝ} {o : J}

structure IsScale (t : M → J → ℂ) (ρ : ℝ) (U : M → ℝ) : Prop where
  continuous : Continuous U
  psh : ∀ p, SmoothPshAt (fun q => Real.log (U q)) p
  sum_le : ∀ p, ∑ j, ‖t p j‖ ^ 2 ≤ U p
  exists_section : ∀ p, ∃ s, IsSection s (ball (M.proj p) (U p)⁻¹) ∧ s (M.proj p) = p ∧
    ∀ y ∈ ball (M.proj p) (U p)⁻¹, U (s y) ≤ 2 * U p ∧ U p ≤ 2 * U (s y) ∧
      ‖t (s y) - t p‖ ≤ ρ * (U p * dist y (M.proj p))

theorem isScale_of_diff_le (ht : ∀ p j, SmoothAt ℂ (t · j) p) (hρ : 0 < ρ) (hU : ∀ p, SmoothAt ℝ U p)
    (h0 : ∀ p, 0 < U p) (hpsh : ∀ p, SmoothPshAt (fun q => Real.log (U q)) p) (hs : ∀ p, ∑ j, ‖t p j‖ ^ 2 ≤ U p)
    (hK : ∀ c, IsCompact {p | U p ≤ c}) (hdU : ∀ p ξ, ‖diff U p ξ‖ ≤ U p ^ 2 / 2 * ‖ξ‖)
    (hdt : ∀ p j ξ, ‖diff (t · j) p ξ‖ ≤ ρ * U p / 2 * ‖ξ‖) : IsScale t ρ U := by
  refine ⟨continuous_of_smoothAt hU, hpsh, hs, fun p => ?_⟩
  have hp := h0 p
  have hδ q : SmoothAt ℝ (fun q => 2 * (U q)⁻¹) q := (smoothAt_const _).mul ((hU q).inv (h0 q).ne')
  have hb q ξ : ‖diff (fun q => 2 * (U q)⁻¹) q ξ‖ ≤ ‖ξ‖ := by
    have := h0 q
    grw [diff_comp_real ξ (hU q) ((hasDerivAt_inv this.ne').const_mul 2), norm_mul, hdU]
    exact le_of_eq (by simp; field_simp)
  obtain ⟨s, hs, hsp⟩ := exists_isSection_of_diff_le hδ hb p (inv_pos.2 hp) (by
    convert hK (2 * U p) using 3 with q
    have := h0 q
    field_simp
    norm_num)
  have hc := mem_ball_self (x := M.proj p) (inv_pos.2 hp)
  have key : ∀ y ∈ ball (M.proj p) (U p)⁻¹, U (s y) ≤ 2 * U p ∧ U p ≤ 2 * U (s y) := fun y hy => by
    have h := hs.norm_sub_le (convex_ball _ _) hδ zero_le_one (fun _ _ ξ => by simpa using hb _ ξ) hc hy
    rw [hsp, one_mul] at h
    obtain ⟨h1, h2⟩ := abs_le.1 (h.trans (mem_ball_iff_norm.1 hy).le)
    have := h0 (s y)
    field_simp at h1 h2
    constructor <;> linarith
  refine ⟨s, hs, hsp, fun y hy => ⟨(key y hy).1, (key y hy).2, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_⟩⟩
  have := hs.norm_sub_le (convex_ball _ _) (fun q => (ht q j).real) (mul_pos hρ hp).le
    (fun y hy ξ => by grw [hdt, (key y hy).1]; linarith) hc hy
  rwa [hsp, mul_assoc, ← dist_eq_norm y] at this

def Interpolates (t : M → J → ℂ) (r : ℝ) (w : M → ℝ) : Prop :=
  ∀ S, IsSeparated t r S → ∀ a : M → ℂ, ∑ z ∈ S, ‖a z‖ ^ 2 ≤ 1 → ∀ ε > 0, ∃ h : M → ℂ, (∀ p, SmoothAt ℂ h p) ∧
    Integrable (fun p => ‖h p‖ ^ 2 / w p) ∧ (∀ p, ‖h p‖ ^ 2 ≤ w p) ∧ ∀ z ∈ S, ‖h z - a z‖ ≤ ε

omit [Fintype J] in
theorem Interpolates.mono {w w' : M → ℝ} (H : Interpolates t r w) (h0 : ∀ p, 0 < w p) (hw : ∀ p, w p ≤ w' p)
    (hc : Continuous w') : Interpolates t r w' := fun S hS a ha ε hε => by
  obtain ⟨h, h1, h2, h3, h4⟩ := H S hS a ha ε hε
  have := continuous_of_smoothAt h1
  refine ⟨h, h1, h2.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun p => ?_),
    fun p => (h3 p).trans (hw p), h4⟩
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) ((h0 p).le.trans (hw p)))]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (h0 p) (hw p)

theorem pi_norm_sq_le {a : J → ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ j, ‖a j‖ ^ 2 ≤ c) : ‖a‖ ^ 2 ≤ c :=
  (Real.le_sqrt (norm_nonneg _) hc).1
    ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => Real.le_sqrt_of_sq_le (h j))

theorem IsScale.exists_weight (hU : IsScale t ρ U) (ht : ∀ p j, SmoothAt ℂ (t · j) p) (h1 : ∀ p, t p o = 1)
    {x : Fin d → J} (hx : ∀ p i, M.proj p i = t p (x i)) {ψ : M → ℝ} {K : ℕ}
    (hψ : ∀ p, SmoothPshAt (fun q => ψ q + K * potential t q) p) : ∃ φ : M → ℝ, ∀ p, SmoothPshAt φ p ∧
      Real.exp (φ p) ≤ Real.exp (ψ p) ^ (d + 1) * U p ^ ((d + 1) * (K + 4) + 5) ∧
      (Real.exp (ψ p) * U p ^ 4) ^ (d + 1) * U p ^ 4 ≤ Real.exp (φ p) ∧ ∀ ξ, ‖ξ‖ ^ 2 ≤ 2 * U p ^ 2 * levi φ p ξ := by
  refine ⟨fun q => (d + 1) * (ψ q + K * potential t q) + (4 * d + 8) * Real.log (U q) + potential t q, fun p => ?_⟩
  have ho : t p o ≠ 0 := by simp [h1]
  have hP := smoothPshAt_potential (ht p) ho
  have hQ := ((hψ p).const_mul (c := d + 1) (by positivity)).add ((hU.psh p).const_mul (c := 4 * d + 8) (by positivity))
  have hS : 1 ≤ ∑ j, ‖t p j‖ ^ 2 := by simpa [h1] using sq_le_sum (t p) o
  have hU0 : 0 < U p := by linarith [hU.sum_le p]
  refine ⟨hQ.add hP, ?_, ?_, fun ξ => ?_⟩
  · rw [← Real.exp_log hU0]
    simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    grw [show potential t p ≤ Real.log (U p) from Real.log_le_log (by linarith) (hU.sum_le p)]
    push_cast; linarith
  · rw [← Real.exp_log hU0]
    simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    grw [← show 0 ≤ potential t p from Real.log_nonneg hS]
    push_cast; linarith
  · have := hP.nonneg ξ
    grw [levi_add ξ hQ.smoothAt hP.smoothAt, ← hQ.nonneg ξ, zero_add, ← hU.sum_le p]
    refine pi_norm_sq_le (by positivity) fun i => ?_
    have h : diff (M.proj · i) p ξ = ξ i := by
      simpa using diff_comp (p := p) ξ smoothAt_proj (hasFDerivAt_apply i _)
    simpa [h1, ← hx, h] using norm_diff_div_sq_le (ht p) ho (x i) ξ

theorem exists_interpolates_of_isScale (o : J) (x : Fin d → J) (hr : 0 < r) : ∃ ρ > 0, ∃ c > 0, ∃ n : ℕ,
    ∀ M : RiemannDomain d, M.IsPseudoconvex → ∀ (t : M → J → ℂ) (U : M → ℝ), (∀ p j, SmoothAt ℂ (t · j) p) →
      (∀ p, t p o = 1) → (∀ p i, M.proj p i = t p (x i)) → IsScale t ρ U → Interpolates t r fun p => c * U p ^ n := by
  obtain ⟨K, hK⟩ := exists_pole_weight d o hr
  obtain ⟨ρ, hρ, hpole, hρr, hρ1⟩ := (hK.and ((eventually_le_nhds (show 0 < r / 18 by positivity)).and
    (eventually_le_nhds (show (0 : ℝ) < 1 / 6 by norm_num)))).exists_gt
  clear hK
  obtain ⟨A, hA, hcorr⟩ := exists_correction d (B := 8 * 4096 ^ (d + 1)) (by positivity)
  obtain ⟨n, hn⟩ : ∃ n, (d + 1) * (K + 4) + 5 = n := ⟨_, rfl⟩
  refine ⟨ρ, hρ, 4 * 2 ^ n * A, by positivity, n + d * 2, fun M hM t U ht h1 hx hU S hS a ha ε hε => ?_⟩
  have hU1 p : 1 ≤ U p := by simpa [h1] using (sq_le_sum (t p) o).trans (hU.sum_le p)
  have hU0 p : 0 < U p := one_pos.trans_le (hU1 p)
  choose σ hσ hσp hup hlow hlip using hU.exists_section
  have hc z : M.proj z ∈ ball (M.proj z) (U z)⁻¹ := mem_ball_self (inv_pos.2 (hU0 z))
  have hconn z := (convex_ball _ _).isPreconnected.image _ (hσ z).continuousOn
  have hsmall z : ∀ p ∈ σ z '' ball (M.proj z) (U z)⁻¹, ‖t p - t z‖ ≤ ρ := by
    rintro _ ⟨y, hy, rfl⟩
    have := hU0 z
    grw [hlip z y hy, (mem_ball.1 hy).le, mul_inv_cancel₀ this.ne', mul_one]
  obtain ⟨η, hη, hηρ, hηε⟩ : ∃ η > 0, η ≤ ρ ∧ ∀ z ∈ S,
      η ^ 2 * ((36 * Fintype.card J + 1) ^ (d + 1) * (2 * U z) ^ n * A * U z ^ (d * 2)) ≤ ε ^ 2 :=
    ((eventually_le_nhds hρ).and ((eventually_all_finset S).2 fun z _ =>
      (((continuous_pow 2).tendsto (0 : ℝ)).mul_const _).eventually_le_const (by simpa using pow_pos hε 2))).exists_gt
  obtain ⟨ψ, hψ0, hψ, hψS⟩ := hpole M t ht h1 S hS η hη hηρ
  replace hψS z hz y hy := hψS z hz _ (hconn z) ⟨_, hc z, hσp z⟩ (hsmall z) _ ⟨y, hy, rfl⟩
  choose φ hφ hφup hφlow hφlevi using hU.exists_weight ht h1 hx hψ
  rw [hn] at hφup
  obtain ⟨h, G, hh, hG, hhG, hhS⟩ := by
    refine hcorr M hM S U φ σ a hU1 hφ hσ ha (fun z hz z' hz' p hp hp' => ?_) fun z hz y hy hfar ξ => ?_
    · have : Nonempty J := ⟨o⟩
      obtain ⟨s, hs⟩ := Finite.exists_max fun j => ‖t z j‖
      have he : t z = t z' := by
        refine hS z hz z' hz' s _ hs ((hconn z).union p hp hp' (hconn z')) (.inl ⟨_, hc z, hσp z⟩)
          (.inr ⟨_, hc z', hσp z'⟩) fun q hq => (close_of_norm_le (η := 3 * ρ) (h1 z) hs ?_ (by linarith)).mono (by linarith)
        simp only [← dist_eq_norm] at hsmall ⊢
        rcases hq with hq | hq
        · linarith [hsmall z q hq]
        · linarith [hsmall z' q hq, hsmall z' p hp', hsmall z p hp, dist_triangle (t q) (t p) (t z),
            dist_triangle_right (t q) (t p) (t z')]
      have he' : M.proj z = M.proj z' := funext fun i => by rw [hx, hx, he]
      have := (hσ z).eqOn_of_mem (hσ z') hp hp' ⟨hc z, he' ▸ hc z'⟩
      rwa [hσp, he', hσp] at this
    · have := hU0 z
      have := (hφ (σ z y)).nonneg ξ
      have h2 : dist y (M.proj z) ≤ ‖t (σ z y) - t z‖ := (dist_pi_le_iff (norm_nonneg _)).2 fun i => by
        simpa only [Pi.sub_apply, ← hx, (hσ z).proj_eq y hy, dist_eq_norm] using norm_le_pi_norm (t (σ z y) - t z) (x i)
      have h3 := pi_norm_sq_le (hU0 z).le fun j => (sq_le_sum (t z) j).trans (hU.sum_le z)
      have h4 : (1 / 4) ^ 2 ≤ (2 * U (σ z y)) ^ 2 * (16 * (2 * U (σ z y)) ^ 2 * Real.exp (ψ (σ z y))) := by
        grw [← hlow z y hy, ← hlow z y hy, hfar, h2, mul_pow, (hψS z hz y hy).1, h3]
      have h5 : 4096⁻¹ ≤ Real.exp (ψ (σ z y)) * U (σ z y) ^ 4 := by linarith
      grw [← hφlow, ← h5, hφlevi (σ z y), hlow z y hy, inv_pow]
      exact le_of_eq (by field_simp; ring)
  clear hpole hcorr
  replace hhG p : ‖h p‖ ^ 2 ≤ 4 * U p ^ n * G p := by
    have := hU0 p
    have h2 : Real.exp (φ p) ≤ U p ^ n := by grw [hφup, hψ0]; simp
    exact (hhG p).trans (mul_le_mul_of_nonneg_right (by linarith [one_le_pow₀ (n := n) (hU1 p)]) (hG.nonneg p))
  refine ⟨h, hh, ?_, fun p => ?_, fun z hz => ?_⟩
  · have := continuous_of_smoothAt hh
    have := hU.continuous
    refine (hG.integrable.div_const (2 ^ n * A)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall fun p => ?_)
    have := hU0 p
    dsimp only
    grw [Real.norm_of_nonneg (by positivity), ← pow_le_pow_right₀ (hU1 p) (n.le_add_right _), hhG]
    exact le_of_eq (by field_simp)
  · have := hU0 p
    have h2 := hG.sq_le (hσ p) (by positivity) hh (c := 4 * (2 * U p) ^ n) (by positivity) fun y hy => by
      have := hG.nonneg (σ p y)
      have := hU0 (σ p y)
      grw [hhG, hup p y hy]
    rw [hσp, inv_pow, div_inv_eq_mul] at h2
    exact h2.trans_eq (by ring)
  · have := hU0 z
    have hsub : ball (M.proj z) (η / U z) ⊆ ball (M.proj z) (U z)⁻¹ :=
      ball_subset_ball (by rw [← one_div]; gcongr; linarith)
    have h2 := hG.sq_le ((hσ z).mono isOpen_ball hsub) (by positivity) (fun p => (hh p).sub (smoothAt_const (a z)))
      (c := ((36 * Fintype.card J + 1) * η ^ 2) ^ (d + 1) * (2 * U z) ^ n) (by positivity) fun y hy => by
        have hy' := (lt_div_iff₀' this).1 (mem_ball.1 hy)
        have := hG.nonneg (σ z y)
        have := hU0 (σ z y)
        have h3 : ‖t (σ z y) - t z‖ ≤ η := by grw [hlip z y (hsub hy), hy'.le, hρ1]; linarith
        grw [hhS z hz y (hsub hy) (by linarith), hφup, (hψS z hz y (hsub hy)).2 h3, hup z y (hsub hy)]
    rw [hσp] at h2
    refine le_of_sq_le_sq (h2.trans (le_of_eq_of_le ?_ (hηε z hz))) hε.le
    rw [div_pow, mul_pow _ (η ^ 2)]
    field_simp
    ring

theorem exists_interpolates (o : J) (x : Fin d → J) (hr : 0 < r) (k : ℕ) (b : ℝ) : ∃ c > 0, ∃ n : ℕ,
    ∀ M : RiemannDomain d, M.IsPseudoconvex → ∀ (t : M → J → ℂ) (N : M → ℝ), (∀ p j, SmoothAt ℂ (t · j) p) →
      (∀ p, t p o = 1) → (∀ p i, M.proj p i = t p (x i)) → (∀ p, SmoothAt ℝ N p) →
      (∀ p, SmoothPshAt (fun q => Real.log (N q)) p) → (∀ p, ∑ j, ‖t p j‖ ^ 2 ≤ N p) → (∀ c, IsCompact {p | N p ≤ c}) →
      (∀ p ξ, ‖diff N p ξ‖ ≤ b * N p ^ (k + 2) * ‖ξ‖) → (∀ p j ξ, ‖diff (t · j) p ξ‖ ≤ b * N p ^ (k + 1) * ‖ξ‖) →
        Interpolates t r fun p => c * N p ^ n := by
  obtain ⟨ρ, hρ, c, hc, n, H⟩ := exists_interpolates_of_isScale o x hr
  obtain ⟨B, hB1, hB2, hB3⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (b / (ρ / 2))).and
    (eventually_ge_atTop (b * (2 * (k + 1)))))).exists
  refine ⟨c * B ^ n, by positivity, (k + 1) * n, fun M hM t N ht h1 hx hN hpsh hs hK hdN hdt => ?_⟩
  have hN1 p : 1 ≤ N p := by simpa [h1] using (sq_le_sum (t p) o).trans (hs p)
  have hle p : N p ≤ B * N p ^ (k + 1) :=
    (le_self_pow₀ (hN1 p) k.succ_ne_zero).trans (le_mul_of_one_le_left (by have := hN1 p; positivity) hB1)
  have hU p : SmoothAt ℝ (fun p => B * N p ^ (k + 1)) p := (smoothAt_const B).mul ((hN p).pow _)
  simp only [mul_assoc, pow_mul, ← mul_pow]
  refine H M hM t _ ht h1 hx (isScale_of_diff_le ht hρ hU (fun p => by linarith [hN1 p, hle p]) (fun p => ?_)
    (fun p => (hs p).trans (hle p)) (fun c => (hK c).of_isClosed_subset
      (isClosed_le (continuous_of_smoothAt hU) continuous_const) fun p hp => (hle p).trans hp)
    (fun p ξ => ?_) fun p j ξ => ?_)
  · convert (smoothPshAt_const (Real.log B)).add ((hpsh p).const_mul (Nat.cast_nonneg (k + 1))) using 2 with q
    have := hN1 q
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  · have := hN1 p
    grw [diff_comp_real ξ (hN p) ((hasDerivAt_pow (k + 1) _).const_mul B), norm_mul, hdN,
      Real.norm_of_nonneg (by positivity), (le_div_iff₀ (by positivity)).2 hB3]
    exact le_of_eq (by push_cast; field_simp; ring)
  · have := hN1 p
    grw [hdt, (div_le_iff₀ (by positivity)).1 hB2]
    exact le_of_eq (by ring)

end Interpolation

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
