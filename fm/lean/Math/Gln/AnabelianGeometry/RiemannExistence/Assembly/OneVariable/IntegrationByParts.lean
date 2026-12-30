import Gln.AnabelianGeometry.RiemannExistence.OneVariableStatement
import Gln.AnabelianGeometry.RiemannExistence.Analysis.Cutoff
import Gln.AnabelianGeometry.RiemannExistence.Analysis.CauchyRiemannSolution.RieszRepresentation
import Gln.AnabelianGeometry.RiemannExistence.Analysis.WeylLemmaCover
import Gln.AnabelianGeometry.RiemannExistence.Analysis.HolomorphicGrowth
import Gln.AnabelianGeometry.RiemannExistence.Analysis.Liouville
import Gln.AnabelianGeometry.RiemannExistence.Analysis.CharacteristicPolynomial

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Complex Metric Filter Topology Set
open scoped Classical

namespace WirtingerWeakHolomorphy

variable {S : Set ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Base S}

theorem dbar_mul' {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => f w * g w) z = dbar f z * g z + f z * dbar g z := by
  unfold dbar
  rw [show (fun w => f w * g w) = f * g from rfl, fderiv_mul hf hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem dbar_sum {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ) {z : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    dbar (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, dbar (f i) z := by
  unfold dbar
  first
  | rw [fderiv_fun_sum hf]
  | rw [show (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, f i from
      funext fun w => (Finset.sum_apply w s f).symm, fderiv_sum hf]
  simp only [ContinuousLinearMap.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem dbarOnCover_mul (hc : Cov S Y p) {a b : Y → ℂ} (ha : SmoothY p a) (hb : SmoothY p b) (y : Y) :
    dbarOnCover p (fun y => a y * b y) y = dbarOnCover p a y * b y + a y * dbarOnCover p b y := by
  obtain ⟨V, s, hs, hV, hsy, -, -⟩ := IneqAux.exists_sec hc y
  have key : ∀ z ∈ V, dbarOnCover p (fun y => a y * b y) (s z) =
      dbarOnCover p a (s z) * b (s z) + a (s z) * dbarOnCover p b (s z) := by
    intro z hz
    rw [dbarOnCover_apply_section hc hs _ hz, dbarOnCover_apply_section hc hs _ hz, dbarOnCover_apply_section hc hs _ hz]
    exact dbar_mul' (smoothY_diffAt ha hs hz) (smoothY_diffAt hb hs hz)
  have := key _ hV
  rwa [hsy] at this

theorem poly_contDiff (P : Polynomial ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ => P.eval z) :=
  (P.differentiable.contDiff).restrict_scalars ℝ

theorem smooth_polynomial_eval_proj (P : Polynomial ℂ) : SmoothY p (fun y => P.eval ((p y : Base S) : ℂ)) := by
  intro V s hs
  exact (poly_contDiff P).contDiffOn.congr fun z hz => by
    simp only [Function.comp_apply, hs.2.2.2 z hz]

theorem dbarOnCover_polynomial_eval_proj (hc : Cov S Y p) (P : Polynomial ℂ) (y : Y) :
    dbarOnCover p (fun y => P.eval ((p y : Base S) : ℂ)) y = 0 := by
  obtain ⟨V, s, hs, hV, hsy, -, -⟩ := IneqAux.exists_sec hc y
  have key : ∀ z ∈ V, dbarOnCover p (fun y => P.eval ((p y : Base S) : ℂ)) (s z) = 0 := by
    intro z hz
    rw [dbarOnCover_apply_section hc hs _ hz]
    have he : ((fun y => P.eval ((p y : Base S) : ℂ)) ∘ s) =ᶠ[𝓝 z] fun w => P.eval w := by
      filter_upwards [hs.1.mem_nhds hz] with w hw
      simp only [Function.comp_apply, hs.2.2.2 w hw]
    rw [dbar_congr_of_eventuallyEq he]
    exact dbar_eq_zero_of_differentiableAt (P.differentiable z)
  have := key _ hV
  rwa [hsy] at this

theorem complexTrace_eq_sum_fibre (hc : Cov S Y p) (F : Y → ℂ) (z : ℂ) (h : z ∉ S) :
    fibreTrace₂ p F z = ∑ y ∈ (hc.fib ⟨z, h⟩).toFinset, F y := by
  rw [fibreTrace₂, dif_neg h, finsum_mem_eq_finite_toFinset_sum _ (hc.fib ⟨z, h⟩)]

theorem complexTrace_eq_re_add_im (hc : Cov S Y p) (F : Y → ℂ) (z : ℂ) :
    fibreTrace₂ p F z = (trY p (fun y => (F y).re) z : ℂ) + (trY p (fun y => (F y).im) z : ℂ) * I := by
  by_cases h : z ∈ S
  · simp [fibreTrace₂, trY, h]
  · rw [complexTrace_eq_sum_fibre hc F z h, IneqAux.trY_eq_sum_fibre hc _ z h, IneqAux.trY_eq_sum_fibre hc _ z h]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => (Complex.re_add_im (F y)).symm

theorem complexTrace_sub (hc : Cov S Y p) (F G : Y → ℂ) (z : ℂ) :
    fibreTrace₂ p (fun y => F y - G y) z = fibreTrace₂ p F z - fibreTrace₂ p G z := by
  by_cases h : z ∈ S
  · simp [fibreTrace₂, h]
  · rw [complexTrace_eq_sum_fibre hc _ z h, complexTrace_eq_sum_fibre hc _ z h, complexTrace_eq_sum_fibre hc _ z h, Finset.sum_sub_distrib]

theorem complexTrace_add (hc : Cov S Y p) (F G : Y → ℂ) (z : ℂ) :
    fibreTrace₂ p (fun y => F y + G y) z = fibreTrace₂ p F z + fibreTrace₂ p G z := by
  by_cases h : z ∈ S
  · simp [fibreTrace₂, h]
  · rw [complexTrace_eq_sum_fibre hc _ z h, complexTrace_eq_sum_fibre hc _ z h, complexTrace_eq_sum_fibre hc _ z h, Finset.sum_add_distrib]

theorem complexTrace_zero (z : ℂ) : fibreTrace₂ p (fun _ => (0 : ℂ)) z = 0 := by
  unfold fibreTrace₂; split_ifs <;> simp

theorem complexTrace_eq_sum_sections {ι : Type} [Fintype ι] {σ : ι → ℂ → Y} {w : ℂ}
    (h : ∀ c : Y → ℝ, trY p c w = ∑ i, c (σ i w)) (hc : Cov S Y p) (F : Y → ℂ) :
    fibreTrace₂ p F w = ∑ i, F (σ i w) := by
  rw [complexTrace_eq_re_add_im hc, h, h]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Complex.re_add_im _

theorem integrable_complexTrace (hc : Cov S Y p) {F : Y → ℂ} (hF : Continuous F) (hFs : HasCompactSupport F) :
    Integrable (fibreTrace₂ p F) := by
  have hr := IneqAux.continuous_and_hasCompactSupport_trY hc (F := fun y => (F y).re) (continuous_re.comp hF)
    (hFs.comp_left Complex.zero_re)
  have hi := IneqAux.continuous_and_hasCompactSupport_trY hc (F := fun y => (F y).im) (continuous_im.comp hF)
    (hFs.comp_left Complex.zero_im)
  have e : fibreTrace₂ p F = fun z => (trY p (fun y => (F y).re) z : ℂ) + (trY p (fun y => (F y).im) z : ℂ) * I :=
    funext (complexTrace_eq_re_add_im hc F)
  rw [e]
  exact ((hr.1.integrable_of_hasCompactSupport hr.2).ofReal).add
    (((hi.1.integrable_of_hasCompactSupport hi.2).ofReal).mul_const I)

theorem int_fderiv_c {G : ℂ → ℂ} (hG : ContDiff ℝ 1 G) (hGs : HasCompactSupport G) (v : ℂ) :
    Integrable (fun z => fderiv ℝ G z v) ∧ ∫ z, fderiv ℝ G z v = 0 := by
  have hcont : Continuous (fun z => fderiv ℝ G z v) :=
    (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hsupp : HasCompactSupport (fun z => fderiv ℝ G z v) := hGs.fderiv_apply (𝕜 := ℝ) v
  have hint : Integrable (fun z => fderiv ℝ G z v) := hcont.integrable_of_hasCompactSupport hsupp
  refine ⟨hint, ?_⟩
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : ℂ => (1 : ℂ)) (g := G) (v := v) (by simp) (by simpa using hint)
    (by simpa using hG.continuous.integrable_of_hasCompactSupport hGs)
    (fun x _ => differentiableAt_const _) (fun x _ => (hG.differentiable (by norm_num)) x)
  simpa using key

theorem integral_fibreTrace_dbarOnCover_eq_zero (hc : Cov S Y p) {b : Y → ℂ} (hb : SmoothY p b) (hs : HasCompactSupport b) :
    ∫ z, fibreTrace₂ p (dbarOnCover p b) z = 0 := by
  have hre0 : ∀ y, y ∉ tsupport b → (b y).re = 0 := fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, Complex.zero_re]
  have him0 : ∀ y, y ∉ tsupport b → (b y).im = 0 := fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, Complex.zero_im]
  have hFr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (trY p (fun y => (b y).re)) :=
    e1_tr_contDiff hc hs _ hre0 fun V σ hσ => reCLM.contDiff.comp_contDiffOn (hb V σ hσ)
  have hFi : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (trY p (fun y => (b y).im)) :=
    e1_tr_contDiff hc hs _ him0 fun V σ hσ => imCLM.contDiff.comp_contDiffOn (hb V σ hσ)
  have hFe : fibreTrace₂ p b = fun z => (ofRealCLM (trY p (fun y => (b y).re) z)) +
      (ofRealCLM (trY p (fun y => (b y).im) z)) * I := by
    funext z; rw [complexTrace_eq_re_add_im hc]; simp
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fibreTrace₂ p b) := by
    rw [hFe]
    exact (ofRealCLM.contDiff.comp hFr).add ((ofRealCLM.contDiff.comp hFi).mul contDiff_const)
  have hFs : HasCompactSupport (fibreTrace₂ p b) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((e1_tr_supp hc hs _ hre0).1.isCompact.union (e1_tr_supp hc hs _ him0).1.isCompact) ?_
    intro z hz
    by_contra hn
    apply hz
    rw [complexTrace_eq_re_add_im hc]
    simp only [Set.mem_union, not_or] at hn
    rw [image_eq_zero_of_notMem_tsupport hn.1, image_eq_zero_of_notMem_tsupport hn.2]
    simp
  have hpt : ∀ z, fibreTrace₂ p (dbarOnCover p b) z = dbar (fibreTrace₂ p b) z := by
    intro z
    by_cases hz : z ∈ S
    · have h0 : fibreTrace₂ p b =ᶠ[𝓝 z] 0 := by
        filter_upwards [(e1_tr_supp hc hs _ hre0).2 z hz, (e1_tr_supp hc hs _ him0).2 z hz]
          with w h1 h2
        rw [complexTrace_eq_re_add_im hc, h1, h2]; simp
      rw [dbar_zero h0]; simp [fibreTrace₂, hz]
    · obtain ⟨V, hzV, hVo, ι, hι, σ, hσ, htr⟩ := e1_local hc z hz
      have he : fibreTrace₂ p b =ᶠ[𝓝 z] fun w => ∑ i, b (σ i w) := by
        filter_upwards [hVo.mem_nhds hzV] with w hw
        exact complexTrace_eq_sum_sections (htr w hw) hc b
      rw [dbar_congr_of_eventuallyEq he, dbar_sum Finset.univ (fun i w => b (σ i w))
        (fun i _ => smoothY_diffAt hb (hσ i) hzV), complexTrace_eq_sum_sections (htr z hzV) hc]
      exact Finset.sum_congr rfl fun i _ => dbarOnCover_apply_section hc (hσ i) b hzV
  have hI : (∫ z, fibreTrace₂ p (dbarOnCover p b) z) = ∫ z, dbar (fibreTrace₂ p b) z :=
    integral_congr_ae (Eventually.of_forall hpt)
  rw [hI]
  obtain ⟨h1, h2⟩ := int_fderiv_c (hF.of_le IneqAux.one_le_top') hFs 1
  obtain ⟨h3, h4⟩ := int_fderiv_c (hF.of_le IneqAux.one_le_top') hFs I
  simp only [dbar]
  rw [integral_const_mul, integral_add h1 (h3.const_mul I), integral_const_mul, h2, h4]
  simp

theorem weak_f0 (hc : Cov S Y p) {χ g u : Y → ℂ} (P : Polynomial ℂ) (hχ : SmoothY p χ)
    (hχs : HasCompactSupport χ)
    (hg : ∀ y, g y * P.eval ((p y : Base S) : ℂ) = dbarOnCover p χ y)
    (hu : ∀ a : Y → ℂ, SmoothY p a → HasCompactSupport a →
        ∫ z, fibreTrace₂ p (fun y => u y * dbarOnCover p a y) z = - ∫ z, fibreTrace₂ p (fun y => g y * a y) z)
    (a : Y → ℂ) (ha : SmoothY p a) (has : HasCompactSupport a) :
    ∫ z, fibreTrace₂ p (fun y => (χ y - P.eval ((p y : Base S) : ℂ) * u y) * dbarOnCover p a y) z = 0 := by
  have hQs : SmoothY p (fun y => P.eval ((p y : Base S) : ℂ)) := smooth_polynomial_eval_proj P
  have hQa : SmoothY p (fun y => P.eval ((p y : Base S) : ℂ) * a y) :=
    fun V s hs => (hQs V s hs).mul (ha V s hs)
  have hQas : HasCompactSupport (fun y => P.eval ((p y : Base S) : ℂ) * a y) := has.mul_left
  have hdQa : ∀ y, dbarOnCover p (fun y => P.eval ((p y : Base S) : ℂ) * a y) y =
      P.eval ((p y : Base S) : ℂ) * dbarOnCover p a y := by
    intro y; rw [dbarOnCover_mul hc hQs ha, dbarOnCover_polynomial_eval_proj hc P y]; ring
  have hXint : Integrable (fibreTrace₂ p (fun y => χ y * dbarOnCover p a y)) :=
    integrable_complexTrace hc ((IneqAux.continuous_dzOnCover_and_dbarOnCover hc hχ).1.mul (IneqAux.continuous_dzOnCover_and_dbarOnCover hc ha).2.2) hχs.mul_right
  have hDint : Integrable (fibreTrace₂ p (fun y => dbarOnCover p χ y * a y)) :=
    integrable_complexTrace hc ((IneqAux.continuous_dzOnCover_and_dbarOnCover hc hχ).2.2.mul (IneqAux.continuous_dzOnCover_and_dbarOnCover hc ha).1) has.mul_left
  have hχa : SmoothY p (fun y => χ y * a y) := fun V s hs => (hχ V s hs).mul (ha V s hs)
  have hibp := integral_fibreTrace_dbarOnCover_eq_zero hc hχa hχs.mul_right
  have hsplit : fibreTrace₂ p (dbarOnCover p (fun y => χ y * a y)) =
      fun z => fibreTrace₂ p (fun y => dbarOnCover p χ y * a y) z + fibreTrace₂ p (fun y => χ y * dbarOnCover p a y) z := by
    funext z; rw [← complexTrace_add hc]; congr 1; funext y; exact dbarOnCover_mul hc hχ ha y
  rw [hsplit, integral_add hDint hXint] at hibp
  have hga : (fun y => g y * (P.eval ((p y : Base S) : ℂ) * a y)) = fun y => dbarOnCover p χ y * a y :=
    funext fun y => by rw [← hg y]; ring
  have hY : ∫ z, fibreTrace₂ p (fun y => u y * dbarOnCover p (fun y => P.eval ((p y : Base S) : ℂ) * a y) y) z =
      - ∫ z, fibreTrace₂ p (fun y => dbarOnCover p χ y * a y) z := by
    rw [hu _ hQa hQas, hga]
  have hpt : (fun z => fibreTrace₂ p (fun y => (χ y - P.eval ((p y : Base S) : ℂ) * u y) * dbarOnCover p a y) z) =
      fun z => fibreTrace₂ p (fun y => χ y * dbarOnCover p a y) z -
        fibreTrace₂ p (fun y => u y * dbarOnCover p (fun y => P.eval ((p y : Base S) : ℂ) * a y) y) z := by
    funext z; rw [← complexTrace_sub hc]; congr 1; funext y; rw [hdQa y]; ring
  rw [hpt]
  by_cases hYi : Integrable
      (fun z => fibreTrace₂ p (fun y => u y * dbarOnCover p (fun y => P.eval ((p y : Base S) : ℂ) * a y) y) z)
  · rw [integral_sub hXint hYi, hY]; linear_combination hibp
  · rw [integral_undef]
    intro hdiff
    apply hYi
    refine (hXint.sub hdiff).congr (Eventually.of_forall fun z => ?_)
    simp

end WirtingerWeakHolomorphy

end NonPolarizableAndCovers

end
