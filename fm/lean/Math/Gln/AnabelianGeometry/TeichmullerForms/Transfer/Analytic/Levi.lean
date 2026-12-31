import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Domain

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set Complex ComplexConjugate
open scoped ContDiff

variable {d : ℕ} {M : RiemannDomain d} {J : Type*} {S : Finset J} {p : M} {φ ψ : M → ℝ} {f g : M → ℂ}
  {u : J → M → ℂ} (ξ : Fin d → ℂ)

theorem delBar_congr (h : f =ᶠ[𝓝 p] g) : delBar f p ξ = delBar g p ξ := by simp only [delBar, diff_congr h]

theorem SmoothAt.delBar_eq_zero (h : SmoothAt ℂ f p) : delBar f p ξ = 0 := by
  simp [delBar, h.diff_smul, ← mul_assoc]

theorem delBar_mul (h : SmoothAt ℝ f p) (h' : SmoothAt ℝ g p) :
    delBar (fun q => f q * g q) p ξ = f p * delBar g p ξ + g p * delBar f p ξ := by
  simp only [delBar, diff_mul _ h h']; ring

theorem delBar_sum (h : ∀ i ∈ S, SmoothAt ℝ (u i) p) :
    delBar (fun q => ∑ i ∈ S, u i q) p ξ = ∑ i ∈ S, delBar (u i) p ξ := by
  simp only [delBar, diff_sum _ h, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]

theorem SmoothAt.eventually_differentiableAt {𝕜 V : Type*} [RCLike 𝕜] [NormedSpace 𝕜 ℂ] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] {f : M → V} (h : SmoothAt 𝕜 f p) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt 𝕜 (fun x => f (sheet q x)) (M.proj q) := by
  obtain ⟨r, hr, hs⟩ := exists_isSection_sheet p
  rw [← map_sheet_nhds, eventually_map]
  filter_upwards [(ContDiffAt.of_le (m := 1) h (by simp)).eventually (by simp), Metric.ball_mem_nhds _ hr]
    with x h1 hx
  rw [hs.proj_eq x hx]
  exact (h1.differentiableAt (by simp)).congr_of_eventuallyEq ((hs.sheet_eq hx).fun_comp f)

theorem SmoothAt.eventually_hasFDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V}
    (h : SmoothAt ℝ f p) : ∀ᶠ q in 𝓝 p, HasFDerivAt (fun x => f (sheet q x)) (diff f q) (M.proj q) :=
  h.eventually_differentiableAt.mono fun _ h => h.hasFDerivAt

theorem SmoothAt.diff_complex (h : SmoothAt ℂ f p) : SmoothAt ℂ (diff f · ξ) p := by
  refine ((h.fderiv_right (m := ∞) le_rfl).clm_apply (contDiffAt_const (c := ξ))).congr_of_eventuallyEq ?_
  filter_upwards [(ContDiffAt.of_le (m := 1) h (by simp)).eventually (by simp), eventually_diff_sheet f p]
    with x h1 h2
  simp [h2, (h1.differentiableAt (by simp)).fderiv_restrictScalars ℝ]

theorem diff_ofReal (h : SmoothAt ℝ φ p) : diff (fun q => (φ q : ℂ)) p ξ = diff φ p ξ :=
  diff_comp ξ h ofRealCLM.hasFDerivAt

theorem diff_conj (h : SmoothAt ℝ f p) : diff (fun q => conj (f q)) p ξ = conj (diff f p ξ) :=
  diff_comp ξ h conjCLE.hasFDerivAt

theorem diff_norm_sq (h : SmoothAt ℝ f p) :
    diff (fun q => ‖f q‖ ^ 2) p ξ = 2 * (conj (f p) * diff f p ξ).re := by
  rw [diff, h.hasFDerivAt.norm_sq.fderiv]
  simp; ring

theorem diff_sum_norm_sq (h : ∀ i ∈ S, SmoothAt ℂ (u i) p) (c : ℂ) :
    diff (fun q => ∑ i ∈ S, ‖u i q‖ ^ 2) p (c • ξ) = 2 * (c * ∑ i ∈ S, conj (u i p) * diff (u i) p ξ).re := by
  rw [diff_sum _ fun i hi => (h i hi).real.norm_sq, Finset.mul_sum, re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [diff_norm_sq _ (h i hi).real, (h i hi).diff_smul, mul_left_comm]

theorem levi_congr (h : φ =ᶠ[𝓝 p] ψ) : levi φ p ξ = levi ψ p ξ := by
  have (ζ : Fin d → ℂ) : diff (diff φ · ζ) p = diff (diff ψ · ζ) p :=
    diff_congr (h.eventuallyEq_nhds.mono fun q hq => by simp only [diff_congr hq])
  simp only [levi, this]

@[simp] theorem levi_const (c : ℝ) : levi (fun _ => c) p ξ = 0 := by simp [levi]

theorem levi_add (h : SmoothAt ℝ φ p) (h' : SmoothAt ℝ ψ p) :
    levi (fun q => φ q + ψ q) p ξ = levi φ p ξ + levi ψ p ξ := by
  have (ζ : Fin d → ℂ) : (diff (fun q => φ q + ψ q) · ζ) =ᶠ[𝓝 p] fun q => diff φ q ζ + diff ψ q ζ := by
    filter_upwards [h.eventually_hasFDerivAt, h'.eventually_hasFDerivAt] with q h1 h2
    exact congr($((h1.add h2).fderiv) ζ)
  simp only [levi, diff_congr (this _), diff_add _ (h.diff_apply _) (h'.diff_apply _)]
  ring

theorem levi_mul (h : SmoothAt ℝ φ p) (h' : SmoothAt ℝ ψ p) :
    levi (fun q => φ q * ψ q) p ξ = φ p * levi ψ p ξ + ψ p * levi φ p ξ +
      (diff φ p ξ * diff ψ p ξ + diff φ p (I • ξ) * diff ψ p (I • ξ)) / 2 := by
  have (ζ : Fin d → ℂ) : (diff (fun q => φ q * ψ q) · ζ) =ᶠ[𝓝 p] fun q => φ q * diff ψ q ζ + ψ q * diff φ q ζ := by
    filter_upwards [h.eventually_hasFDerivAt, h'.eventually_hasFDerivAt] with q h1 h2
    rw [diff, (h1.fun_mul h2).fderiv]
    simp
  simp only [levi, diff_congr (this _), diff_add _ (h.mul (h'.diff_apply _)) (h'.mul (h.diff_apply _)),
    diff_mul _ h (h'.diff_apply _), diff_mul _ h' (h.diff_apply _)]
  ring

theorem levi_sum {φ : J → M → ℝ} (h : ∀ i ∈ S, SmoothAt ℝ (φ i) p) :
    levi (fun q => ∑ i ∈ S, φ i q) p ξ = ∑ i ∈ S, levi (φ i) p ξ := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons i S hi ih =>
    rw [Finset.forall_mem_cons] at h
    simp only [Finset.sum_cons]
    rw [levi_add ξ h.1 (.sum h.2), ih h.2]

theorem levi_comp {G : ℝ → ℝ} (h : SmoothAt ℝ φ p) (hG : ContDiffAt ℝ ∞ G (φ p)) :
    levi (fun q => G (φ q)) p ξ = deriv G (φ p) * levi φ p ξ +
      deriv (deriv G) (φ p) * ((diff φ p ξ ^ 2 + diff φ p (I • ξ) ^ 2) / 4) := by
  have hG' : ContDiffAt ℝ ∞ (deriv G) (φ p) := (hG.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const
  have (ζ : Fin d → ℂ) : (diff (fun q => G (φ q)) · ζ) =ᶠ[𝓝 p] fun q => deriv G (φ q) * diff φ q ζ := by
    filter_upwards [h.eventually_hasFDerivAt,
      h.continuousAt.eventually ((hG.of_le (m := 1) (by simp)).eventually (by simp))] with q h1 h2
    exact congr($(((h2.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt_of_eq _ h1 (by simp)).fderiv) ζ)
  simp only [levi, diff_congr (this _), diff_mul _ (h.comp hG') (h.diff_apply _),
    diff_comp_real _ h (hG'.differentiableAt (by simp)).hasDerivAt]
  ring

theorem levi_const_mul (h : SmoothAt ℝ φ p) (c : ℝ) : levi (fun q => c * φ q) p ξ = c * levi φ p ξ := by
  simp [levi_mul ξ (smoothAt_const c) h]

theorem levi_norm_sq (h : SmoothAt ℂ f p) : levi (fun q => ‖f q‖ ^ 2) p ξ = ‖diff f p ξ‖ ^ 2 := by
  have h1 (c : ℂ) : (diff (fun q => ‖f q‖ ^ 2) · (c • ξ)) =ᶠ[𝓝 p]
      fun q => reCLM (2 * c * (conj (f q) * diff f q ξ)) := by
    filter_upwards [h.eventually_differentiableAt] with q h1
    rw [diff, diff, (h1.restrictScalars ℝ).hasFDerivAt.norm_sq.fderiv, h1.fderiv_restrictScalars ℝ]
    simp; ring
  have hm := h.real.conj.mul (h.real.diff_apply ξ)
  have h2 := diff_congr (h1 1)
  rw [one_smul] at h2
  simp only [levi, h2, diff_congr (h1 I), diff_comp _ ((smoothAt_const _).mul hm) reCLM.hasFDerivAt,
    diff_mul _ (smoothAt_const _) hm, diff_mul _ h.real.conj (h.real.diff_apply ξ), diff_conj _ h.real,
    h.diff_smul, (h.diff_complex ξ).diff_smul]
  simp [Complex.sq_norm, normSq_apply]; ring

theorem levi_sum_norm_sq (h : ∀ i ∈ S, SmoothAt ℂ (u i) p) :
    levi (fun q => ∑ i ∈ S, ‖u i q‖ ^ 2) p ξ = ∑ i ∈ S, ‖diff (u i) p ξ‖ ^ 2 :=
  (levi_sum ξ fun i hi => (h i hi).real.norm_sq).trans (Finset.sum_congr rfl fun i hi => levi_norm_sq ξ (h i hi))

theorem levi_comp_sum_norm_sq {G : ℝ → ℝ} (h : ∀ i ∈ S, SmoothAt ℂ (u i) p)
    (hG : ContDiffAt ℝ ∞ G (∑ i ∈ S, ‖u i p‖ ^ 2)) :
    levi (fun q => G (∑ i ∈ S, ‖u i q‖ ^ 2)) p ξ =
      deriv G (∑ i ∈ S, ‖u i p‖ ^ 2) * ∑ i ∈ S, ‖diff (u i) p ξ‖ ^ 2 +
        deriv (deriv G) (∑ i ∈ S, ‖u i p‖ ^ 2) * ‖∑ i ∈ S, conj (u i p) * diff (u i) p ξ‖ ^ 2 := by
  have h1 := diff_sum_norm_sq ξ h 1
  rw [one_smul] at h1
  rw [levi_comp ξ (.sum fun i hi => (h i hi).real.norm_sq) hG, levi_sum_norm_sq ξ h, h1, diff_sum_norm_sq ξ h]
  generalize ∑ i ∈ S, conj (u i p) * diff (u i) p ξ = z
  congr 2
  simp [Complex.sq_norm, normSq_apply]; ring

theorem levi_log_sum_norm_sq (h : ∀ i ∈ S, SmoothAt ℂ (u i) p) (h0 : ∑ i ∈ S, ‖u i p‖ ^ 2 ≠ 0) :
    levi (fun q => Real.log (∑ i ∈ S, ‖u i q‖ ^ 2)) p ξ =
      ((∑ i ∈ S, ‖u i p‖ ^ 2) * ∑ i ∈ S, ‖diff (u i) p ξ‖ ^ 2 -
        ‖∑ i ∈ S, conj (u i p) * diff (u i) p ξ‖ ^ 2) / (∑ i ∈ S, ‖u i p‖ ^ 2) ^ 2 := by
  rw [levi_comp_sum_norm_sq ξ h (Real.contDiffAt_log.2 h0), Real.deriv_log', deriv_inv]
  field_simp
  ring

theorem norm_sum_mul_sq_le (S : Finset J) (a b : J → ℂ) :
    ‖∑ i ∈ S, a i * b i‖ ^ 2 ≤ (∑ i ∈ S, ‖a i‖ ^ 2) * ∑ i ∈ S, ‖b i‖ ^ 2 := by
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq S _ _)
  gcongr
  exact norm_sum_le_of_le _ fun i _ => norm_mul_le _ _

theorem smoothPshAt_const (c : ℝ) : SmoothPshAt (fun _ => c) p := ⟨smoothAt_const c, by simp⟩

theorem SmoothPshAt.add (h : SmoothPshAt φ p) (h' : SmoothPshAt ψ p) : SmoothPshAt (fun q => φ q + ψ q) p :=
  ⟨h.1.add h'.1, fun ξ => levi_add ξ h.1 h'.1 ▸ add_nonneg (h.2 ξ) (h'.2 ξ)⟩

theorem SmoothPshAt.const_mul (h : SmoothPshAt φ p) {c : ℝ} (hc : 0 ≤ c) :
    SmoothPshAt (fun q => c * φ q) p :=
  ⟨(smoothAt_const c).mul h.1, fun ξ => levi_const_mul ξ h.1 c ▸ mul_nonneg hc (h.2 ξ)⟩

theorem smoothPshAt_sum_norm_sq (h : ∀ i ∈ S, SmoothAt ℂ (u i) p) :
    SmoothPshAt (fun q => ∑ i ∈ S, ‖u i q‖ ^ 2) p :=
  ⟨.sum fun i hi => (h i hi).real.norm_sq, fun ξ => by rw [levi_sum_norm_sq ξ h]; positivity⟩

theorem smoothPshAt_log_sum_norm_sq (h : ∀ i ∈ S, SmoothAt ℂ (u i) p) (h0 : ∑ i ∈ S, ‖u i p‖ ^ 2 ≠ 0) :
    SmoothPshAt (fun q => Real.log (∑ i ∈ S, ‖u i q‖ ^ 2)) p := by
  refine ⟨(smoothPshAt_sum_norm_sq h).1.log h0, fun ξ => ?_⟩
  rw [levi_log_sum_norm_sq ξ h h0]
  exact div_nonneg (sub_nonneg.2 ((norm_sum_mul_sq_le _ _ _).trans (by simp))) (sq_nonneg _)

structure IsMorphism {N : RiemannDomain d} (π : M → N) : Prop where
  continuous : Continuous π
  proj_eq : ∀ p, N.proj (π p) = M.proj p

namespace IsMorphism
variable {N : RiemannDomain d} {π : M → N} (h : IsMorphism π) {V : Type*} [NormedAddCommGroup V]
include h

theorem isSection {s : (Fin d → ℂ) → M} {U : Set (Fin d → ℂ)} (hs : IsSection s U) :
    IsSection (fun x => π (s x)) U :=
  ⟨hs.isOpen, h.continuous.comp_continuousOn hs.continuousOn, fun x hx => (h.proj_eq _).trans (hs.proj_eq x hx)⟩

theorem smoothAt_iff {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 ℂ] [NormedSpace 𝕜 V] {f : N → V} :
    SmoothAt 𝕜 (fun q => f (π q)) p ↔ SmoothAt 𝕜 f (π p) := by
  obtain ⟨r, hr, hs⟩ := exists_isSection_sheet p
  have := (h.isSection hs).smoothAt_iff (𝕜 := 𝕜) (f := f) (Metric.mem_ball_self hr)
  rw [sheet_proj] at this
  exact this.symm

theorem diff_eq [NormedSpace ℝ V] (f : N → V) (p : M) : diff (fun q => f (π q)) p = diff f (π p) := by
  obtain ⟨r, hr, hs⟩ := exists_isSection_sheet p
  have := (h.isSection hs).diff_eq (f := f) (Metric.mem_ball_self hr)
  rw [sheet_proj] at this
  exact this.symm

theorem smoothPshAt {φ : N → ℝ} (hφ : SmoothPshAt φ (π p)) : SmoothPshAt (fun q => φ (π q)) p := by
  refine ⟨h.smoothAt_iff.2 hφ.smoothAt, fun ξ => ?_⟩
  simpa only [levi, h.diff_eq φ, h.diff_eq (diff φ · ξ), h.diff_eq (diff φ · (I • ξ))] using hφ.nonneg ξ

end IsMorphism

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
