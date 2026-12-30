import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Levi
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Volume

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set Metric MeasureTheory Complex ComplexConjugate
open scoped ContDiff

variable {d : ℕ} {M : RiemannDomain d} {J : Type*} {S : Finset J} {p : M} {f g : M → ℂ} {u : J → M → ℂ}
  {ε ε' : ℂ} {j k : Fin d}

def wirtinger (ε : ℂ) (j : Fin d) (f : M → ℂ) (p : M) : ℂ :=
  2⁻¹ * (diff f p (Pi.single j 1) + ε * diff f p (I • Pi.single j 1))

theorem SmoothAt.wirtinger (h : SmoothAt ℝ f p) : SmoothAt ℝ (wirtinger ε j f) p :=
  (smoothAt_const _).mul ((h.diff_apply _).add ((smoothAt_const _).mul (h.diff_apply _)))

@[simp] theorem wirtinger_const (c : ℂ) : wirtinger ε j (fun _ => c) p = 0 := by simp [wirtinger]

theorem wirtinger_add (h : SmoothAt ℝ f p) (h' : SmoothAt ℝ g p) :
    wirtinger ε j (fun q => f q + g q) p = wirtinger ε j f p + wirtinger ε j g p := by
  simp only [wirtinger, diff_add _ h h']; ring

theorem wirtinger_mul (h : SmoothAt ℝ f p) (h' : SmoothAt ℝ g p) :
    wirtinger ε j (fun q => f q * g q) p = f p * wirtinger ε j g p + g p * wirtinger ε j f p := by
  simp only [wirtinger, diff_mul _ h h']; ring

theorem wirtinger_sum (h : ∀ i ∈ S, SmoothAt ℝ (u i) p) :
    wirtinger ε j (fun q => ∑ i ∈ S, u i q) p = ∑ i ∈ S, wirtinger ε j (u i) p := by
  simp only [wirtinger, diff_sum _ h, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem wirtinger_conj (h : SmoothAt ℝ f p) :
    wirtinger ε j (fun q => conj (f q)) p = conj (wirtinger (conj ε) j f p) := by
  simp [wirtinger, diff_conj _ h, map_ofNat]

theorem diff_comm (h : SmoothAt ℝ f p) (ξ ζ : Fin d → ℂ) : diff (diff f · ξ) p ζ = diff (diff f · ζ) p ξ := by
  have (ξ ζ : Fin d → ℂ) :
      diff (diff f · ξ) p ζ = fderiv ℝ (fderiv ℝ fun x => f (sheet p x)) (M.proj p) ζ ξ := by
    have h1 := ((h.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq
      (eventually_diff_sheet f p)
    rw [diff, (h1.clm_apply (hasFDerivAt_const ξ _)).fderiv]
    simp
  rw [this, this]
  exact h.isSymmSndFDerivAt (by simp) _ _

theorem diff_combination (h : SmoothAt ℝ f p) (h' : SmoothAt ℝ g p) (a b : ℂ) (ξ : Fin d → ℂ) :
    diff (fun q => a * (f q + b * g q)) p ξ = a * (diff f p ξ + b * diff g p ξ) := by
  rw [diff, ((h.hasFDerivAt.fun_add (h'.hasFDerivAt.const_mul b)).const_mul a).fderiv]
  rfl

theorem wirtinger_comm (h : SmoothAt ℝ f p) :
    wirtinger ε j (wirtinger ε' k f) p = wirtinger ε' k (wirtinger ε j f) p := by
  unfold wirtinger
  simp only [diff_combination (h.diff_apply _) (h.diff_apply _), diff_comm h (Pi.single j 1),
    diff_comm h (I • Pi.single j 1)]
  ring

theorem apply_eq_sum_single (L : (Fin d → ℂ) →L[ℝ] ℂ) (ξ : Fin d → ℂ) :
    L ξ = ∑ j, ((ξ j).re * L (Pi.single j 1) + (ξ j).im * L (I • Pi.single j 1)) := by
  simp only [← real_smul, ← L.map_smul, ← map_add, ← map_sum]
  congr 1
  ext i
  simp [Pi.single_apply, Finset.sum_add_distrib]

def del (f : M → ℂ) (p : M) (ξ : Fin d → ℂ) : ℂ := (diff f p ξ - I * diff f p (I • ξ)) / 2

theorem del_eq_sum (ξ : Fin d → ℂ) : del f p ξ = ∑ j, wirtinger (-I) j f p * ξ j := by
  rw [del, apply_eq_sum_single _ ξ, apply_eq_sum_single _ (I • ξ), Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => Complex.ext ?_ ?_ <;> simp [wirtinger] <;> ring

theorem delBar_eq_sum (ξ : Fin d → ℂ) : delBar f p ξ = ∑ j, wirtinger I j f p * conj (ξ j) := by
  rw [delBar, apply_eq_sum_single _ ξ, apply_eq_sum_single _ (I • ξ), Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => Complex.ext ?_ ?_ <;> simp [wirtinger] <;> ring

theorem diff_eq_zero_of_notMem (h : p ∉ tsupport f) : diff f p = 0 :=
  (diff_congr (notMem_tsupport_iff_eventuallyEq.1 h)).trans (diff_const 0)

theorem tsupport_wirtinger_subset : tsupport (wirtinger ε j f) ⊆ tsupport f :=
  closure_minimal (Function.support_subset_iff'.2 fun p hp => by simp [wirtinger, diff_eq_zero_of_notMem hp])
    (isClosed_tsupport f)

structure IsTest (f : M → ℂ) : Prop where
  smoothAt : ∀ p, SmoothAt ℝ f p
  hasCompactSupport : HasCompactSupport f

theorem isTest_zero : IsTest fun _ : M => 0 := ⟨fun _ => smoothAt_const 0, .zero⟩

namespace IsTest

theorem continuous (h : IsTest f) : Continuous f := continuous_of_smoothAt h.1

theorem integrable (h : IsTest f) : Integrable f := h.continuous.integrable_of_hasCompactSupport h.2

theorem memLp (h : IsTest f) : MemLp f 2 := h.continuous.memLp_of_hasCompactSupport h.2

theorem add (h : IsTest f) (h' : IsTest g) : IsTest fun p => f p + g p :=
  ⟨fun p => (h.1 p).add (h'.1 p), h.2.add h'.2⟩

theorem mul (h : IsTest f) (h' : ∀ p, SmoothAt ℝ g p) : IsTest fun p => f p * g p :=
  ⟨fun p => (h.1 p).mul (h' p), h.2.mul_right⟩

theorem star (h : IsTest f) : IsTest fun p => conj (f p) := ⟨fun p => (h.1 p).conj, h.2.comp_left (map_zero _)⟩

theorem sum (h : ∀ i, IsTest (u i)) : IsTest fun p => ∑ i ∈ S, u i p := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ _ (fun _ _ => add) isTest_zero fun i _ => h i

theorem diff_apply (h : IsTest f) (ξ : Fin d → ℂ) : IsTest (diff f · ξ) :=
  ⟨fun p => (h.1 p).diff_apply ξ, .intro h.2 fun p hp => by simp [diff_eq_zero_of_notMem hp]⟩

protected theorem wirtinger (h : IsTest f) (ε : ℂ) (j : Fin d) : IsTest (wirtinger ε j f) :=
  ⟨fun p => (h.1 p).wirtinger, h.2.of_isClosed_subset (isClosed_tsupport _) tsupport_wirtinger_subset⟩

theorem induction {w : M → ℂ} (hw : IsTest w) (P : (M → ℂ) → Prop) (zero : P fun _ => 0)
    (add : ∀ f g, IsTest f → IsTest g → P f → P g → P fun p => f p + g p)
    (small : ∀ p, ∃ V ∈ 𝓝 p, ∀ f, IsTest f → tsupport f ⊆ V → (∀ q, ∃ c : ℝ, 0 ≤ c ∧ f q = w q * c) → P f) :
    P w := by
  let Q (K : Set M) := ∃ θ : M → ℝ, (∀ p, SmoothAt ℝ θ p) ∧ (∀ p, θ p ≤ 1) ∧ EqOn θ 1 K ∧
    ∀ σ : M → ℝ, (∀ p, SmoothAt ℝ σ p) → (∀ p, 0 ≤ σ p) → P fun p => w p * (θ p * σ p : ℝ)
  suffices Q (tsupport w) by
    obtain ⟨θ, -, -, h1, h⟩ := this
    convert h 1 (fun _ => smoothAt_const 1) (fun _ => zero_le_one) with p
    by_cases hp : p ∈ tsupport w
    · simp [h1 hp]
    · simp [image_eq_zero_of_notMem_tsupport hp]
  refine IsCompact.induction_on hw.2 ⟨0, fun _ => smoothAt_const 0, by simp, by simp, by simp [zero]⟩ ?_ ?_ ?_
  · exact fun K K' hK ⟨θ, a, b, c, e⟩ => ⟨θ, a, b, c.mono hK, e⟩
  · rintro K K' ⟨θ, a, b, c, e⟩ ⟨θ', a', b', c', e'⟩
    have h1 p := (smoothAt_const 1).sub (a p)
    refine ⟨fun p => θ p + θ' p * (1 - θ p), fun p => (a p).add ((a' p).mul (h1 p)),
      fun p => by nlinarith [b p, b' p], ?_, fun σ hσ h0 => ?_⟩
    · rintro p (hp | hp)
      · simp [c hp]
      · simp [c' hp]
    convert add _ _ (hw.mul fun p => ((a p).mul (hσ p)).ofReal)
      (hw.mul fun p => ((a' p).mul ((h1 p).mul (hσ p))).ofReal) (e σ hσ h0)
      (e' _ (fun p => (h1 p).mul (hσ p)) fun p => mul_nonneg (sub_nonneg.2 (b p)) (h0 p)) using 2
    push_cast; ring
  intro p _
  obtain ⟨V, hV, hP⟩ := small p
  obtain ⟨r, hr, hs, hsV⟩ := exists_isSection_subset hV
  let b : ContDiffBump (M.proj p) := ⟨r / 3, r / 2, by positivity, by linarith⟩
  have hb : tsupport b ⊆ ball (M.proj p) r := b.tsupport_eq ▸ closedBall_subset_ball (half_lt_self hr)
  have hθ := hs.smoothAt_indicator b.contDiff b.hasCompactSupport hb
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (inter_mem (hs.isOpen_image.mem_nhds ⟨_, mem_ball_self hr, sheet_proj p⟩)
    (continuous_proj.continuousAt b.eventuallyEq_one)), _, hθ,
    fun q => indicator_apply_le' (fun _ => b.le_one) fun _ => zero_le_one,
    fun q hq => (indicator_of_mem hq.1 _).trans hq.2, fun σ hσ h0 => ?_⟩
  refine hP _ (hw.mul fun q => ((hθ q).mul (hσ q)).ofReal) ?_
    fun q => ⟨_, mul_nonneg (indicator_nonneg (fun _ _ => b.nonneg) q) (h0 q), rfl⟩
  refine Subset.trans ?_
    ((hs.tsupport_indicator_subset b.hasCompactSupport hb).trans ((image_mono hb).trans hsV))
  exact closure_mono fun q hq h => hq (by simp only [h, zero_mul, ofReal_zero, mul_zero])

theorem integral_diff (h : IsTest f) (ξ : Fin d → ℂ) : ∫ p, diff f p ξ = 0 := by
  refine h.induction (fun f => ∫ p, diff f p ξ = 0) (by simp) (fun f g hf hg h1 h2 => ?_) fun p => ?_
  · simp only [diff_add ξ (hf.1 _) (hg.1 _)]
    rw [integral_add (hf.diff_apply ξ).integrable (hg.diff_apply ξ).integrable, h1, h2, add_zero]
  obtain ⟨r, hr, hs⟩ := exists_isSection_sheet p
  refine ⟨_, hs.isOpen_image.mem_nhds ⟨_, mem_ball_self hr, sheet_proj p⟩, fun f hf hV _ => ?_⟩
  generalize ball (M.proj p) r = U at *
  generalize sheet p = s at *
  let G := U.indicator fun x => f (s x)
  have hK := hf.2.image continuous_proj
  have h0 x (hx : x ∉ M.proj '' tsupport f) : G x = 0 :=
    indicator_apply_eq_zero.2 fun hU => image_eq_zero_of_notMem_tsupport fun h => hx ⟨_, h, hs.proj_eq x hU⟩
  have h1 x (hx : x ∈ U) : G =ᶠ[𝓝 x] fun x => f (s x) :=
    eventually_of_mem (hs.isOpen.mem_nhds hx) fun y hy => indicator_of_mem hy _
  have h2 x (hx : x ∉ U) : G =ᶠ[𝓝 x] fun _ => 0 := by
    refine eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds ?_) h0
    rintro ⟨q, hq, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hV hq
    exact hx ((hs.proj_eq y hy).symm ▸ hy)
  have hG : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun x => (em (x ∈ U)).elim
    (fun hx => ((hs.smoothAt_iff hx).1 (hf.1 _)).congr_of_eventuallyEq (h1 x hx))
    fun hx => contDiffAt_const.congr_of_eventuallyEq (h2 x hx)
  have hc : HasCompactSupport G := .intro hK h0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s '' U) fun q hq => by
      simp [diff_eq_zero_of_notMem fun h => hq (hV h)], hs.integral_image,
    setIntegral_congr_fun (g := fun x => fderiv ℝ G x ξ) hs.isOpen.measurableSet fun x hx => by
      simp only [hs.diff_eq hx, (h1 x hx).fderiv_eq],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [(h2 x hx).fderiv_eq]]
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := fun _ => 1) (g := G) (v := ξ)
    (by simp) ((((hG.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ ξ)).const_mul 1) ((hG.continuous.integrable_of_hasCompactSupport hc).const_mul 1)
    (by simp) fun x _ => hG.differentiable (by simp) x

theorem integral_wirtinger (h : IsTest f) : ∫ p, wirtinger ε j f p = 0 := by
  simp only [wirtinger, integral_const_mul]
  rw [integral_add (h.diff_apply _).integrable ((h.diff_apply _).integrable.const_mul ε)]
  simp [integral_const_mul, h.integral_diff]

theorem integral_wirtinger_mul (h : IsTest f) (hg : ∀ p, SmoothAt ℝ g p) :
    ∫ p, wirtinger ε j f p * g p = -∫ p, f p * wirtinger ε j g p := by
  rw [eq_neg_iff_add_eq_zero, ← integral_add ((h.wirtinger ε j).mul hg).integrable
    (h.mul fun p => (hg p).wirtinger).integrable, ← (h.mul hg).integral_wirtinger (ε := ε) (j := j)]
  congr 1 with p
  rw [wirtinger_mul (h.1 p) (hg p)]; ring

end IsTest

def IsLocallyL2 (f : M → ℂ) : Prop := ∀ K, IsCompact K → MemLp f 2 (volume.restrict K)

theorem isLocallyL2_of_memLp (h : MemLp f 2) : IsLocallyL2 f := fun K _ => h.restrict K

theorem IsLocallyL2.add (h : IsLocallyL2 f) (h' : IsLocallyL2 g) : IsLocallyL2 fun p => f p + g p :=
  fun K hK => (h K hK).add (h' K hK)

theorem IsLocallyL2.sub (h : IsLocallyL2 f) (h' : IsLocallyL2 g) : IsLocallyL2 fun p => f p - g p :=
  fun K hK => (h K hK).sub (h' K hK)

theorem IsLocallyL2.sum (h : ∀ i, IsLocallyL2 (u i)) : IsLocallyL2 fun p => ∑ i ∈ S, u i p :=
  fun K hK => memLp_finsetSum _ fun i _ => h i K hK

theorem IsLocallyL2.star (h : IsLocallyL2 f) : IsLocallyL2 fun p => conj (f p) := fun K hK => (h K hK).star

theorem IsLocallyL2.continuous_mul (h : IsLocallyL2 f) (hg : Continuous g) : IsLocallyL2 fun p => g p * f p := by
  intro K hK
  obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine (h K hK).of_le_mul (c := c) (hg.aestronglyMeasurable.mul (h K hK).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
  exact norm_mul_le_of_le (hc p hp) le_rfl

theorem isLocallyL2_of_continuous (h : Continuous f) : IsLocallyL2 f := fun _ hK =>
  (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).2 ((h.norm.pow 2).continuousOn.integrableOn_compact hK)

theorem IsTest.integrable_mul_mul {θ : M → ℂ} (h : IsTest θ) (hf : IsLocallyL2 f) (hg : IsLocallyL2 g) :
    Integrable fun p => θ p * f p * g p :=
  IntegrableOn.integrable_of_forall_notMem_eq_zero ((hf.continuous_mul h.continuous _ h.2).integrable_mul (hg _ h.2))
    fun p hp => by simp [image_eq_zero_of_notMem_tsupport hp]

theorem IsTest.integrable_mul {θ : M → ℂ} (h : IsTest θ) (hf : IsLocallyL2 f) : Integrable fun p => θ p * f p := by
  simpa using h.integrable_mul_mul hf (isLocallyL2_of_continuous continuous_one)

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
