import Gln.AnabelianGeometry.RiemannExistence.PuncturedPlaneCoverings

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Complex Metric
open scoped Classical

section E1aux

variable {S : Set ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Base S}

def localSectionFDeriv (p : Y → Base S) (b : Y → ℂ) (y : Y) : ℂ →L[ℝ] ℂ :=
  if h : ∃ V s, IsLocSec p V s ∧ ((p y : Base S) : ℂ) ∈ V ∧ s (p y) = y then
    fderiv ℝ (b ∘ Classical.choose (Classical.choose_spec h)) (p y) else 0

def reMulImDirDeriv (p : Y → Base S) (b : Y → ℂ) (v : ℂ) (y : Y) : ℝ := (b y).re * (localSectionFDeriv p b y v).im

def reMulImFDeriv (f : ℂ → ℂ) (v : ℂ) (w : ℂ) : ℝ := (f w).re * (fderiv ℝ f w v).im

theorem e1_sec_eventuallyEq (hp : IsCoveringMap p) {V₁ V₂ : Set ℂ} {s₁ s₂ : ℂ → Y}
    (h₁ : IsLocSec p V₁ s₁) (h₂ : IsLocSec p V₂ s₂) {z : ℂ} (hz₁ : z ∈ V₁) (hz₂ : z ∈ V₂)
    (he : s₁ z = s₂ z) : s₁ =ᶠ[nhds z] s₂ := by
  obtain ⟨o₁, -, c₁, q₁⟩ := h₁
  obtain ⟨o₂, -, c₂, q₂⟩ := h₂
  obtain ⟨W, hWo, hyW, hinj⟩ := hp.isLocalHomeomorph.isLocallyInjective (s₁ z)
  have m₁ : s₁ ⁻¹' W ∈ nhds z :=
    (c₁.continuousAt (o₁.mem_nhds hz₁)).preimage_mem_nhds (hWo.mem_nhds hyW)
  have m₂ : s₂ ⁻¹' W ∈ nhds z :=
    (c₂.continuousAt (o₂.mem_nhds hz₂)).preimage_mem_nhds (hWo.mem_nhds (he ▸ hyW))
  filter_upwards [m₁, m₂, o₁.mem_nhds hz₁, o₂.mem_nhds hz₂] with w hw₁ hw₂ hv₁ hv₂
  exact hinj hw₁ hw₂ (Subtype.ext (by rw [q₁ w hv₁, q₂ w hv₂]))

theorem localSectionFDeriv_eq_fderiv_comp (hp : IsCoveringMap p) (b : Y → ℂ) {V : Set ℂ} {s : ℂ → Y}
    (hs : IsLocSec p V s) {z : ℂ} (hz : z ∈ V) : localSectionFDeriv p b (s z) = fderiv ℝ (b ∘ s) z := by
  have hpz : ((p (s z) : Base S) : ℂ) = z := hs.2.2.2 z hz
  have h : ∃ V s', IsLocSec p V s' ∧ ((p (s z) : Base S) : ℂ) ∈ V ∧ s' (p (s z)) = s z :=
    ⟨V, s, hs, by rw [hpz]; exact hz, by rw [hpz]⟩
  unfold localSectionFDeriv
  rw [dif_pos h]
  obtain ⟨hs', hz', he⟩ := Classical.choose_spec (Classical.choose_spec h)
  have hzw : ((p (s z) : Base S) : ℂ) ∈ V := by rw [hpz]; exact hz
  have he' : Classical.choose (Classical.choose_spec h) ((p (s z) : Base S) : ℂ)
      = s ((p (s z) : Base S) : ℂ) := by rw [he, hpz]
  rw [((e1_sec_eventuallyEq hp hs' hs hz' hzw he').fun_comp b).fderiv_eq]
  exact congrArg (fderiv ℝ (b ∘ s)) hpz

theorem localSectionFDeriv_eq_zero_of_notMem_tsupport (b : Y → ℂ) {y : Y} (hy : y ∉ tsupport b) : localSectionFDeriv p b y = 0 := by
  unfold localSectionFDeriv
  split_ifs with h
  · obtain ⟨hs, hz, he⟩ := Classical.choose_spec (Classical.choose_spec h)
    have hb : b =ᶠ[nhds y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
    have hc := (hs.2.2.1.continuousAt (hs.1.mem_nhds hz)).tendsto
    rw [he] at hc
    have h0 : b ∘ Classical.choose (Classical.choose_spec h) =ᶠ[nhds ((p y : Base S) : ℂ)]
        fun _ => (0 : ℂ) := hc.eventually hb
    rw [h0.fderiv_eq]
    simp
  · rfl

theorem dzOnCover_eq_localSectionFDeriv (b : Y → ℂ) (y : Y) :
    dzOnCover p b y = (1 / 2 : ℂ) * (localSectionFDeriv p b y 1 - I * localSectionFDeriv p b y I) := by
  unfold dzOnCover localSectionFDeriv dz
  split_ifs <;> simp

theorem dbarOnCover_eq_localSectionFDeriv (b : Y → ℂ) (y : Y) :
    dbarOnCover p b y = (1 / 2 : ℂ) * (localSectionFDeriv p b y 1 + I * localSectionFDeriv p b y I) := by
  unfold dbarOnCover localSectionFDeriv dbar
  split_ifs <;> simp

theorem e1_local (hc : Cov S Y p) (z0 : ℂ) (hz0 : z0 ∉ S) :
    ∃ V : Set ℂ, z0 ∈ V ∧ IsOpen V ∧ ∃ (ι : Type) (_ : Fintype ι) (σ : ι → ℂ → Y),
      (∀ i, IsLocSec p V (σ i)) ∧ ∀ z ∈ V, ∀ c : Y → ℝ, trY p c z = ∑ i, c (σ i z) := by
  have hS : IsOpen Sᶜ := hc.fin.isClosed.isOpen_compl
  obtain ⟨_, U, hxU, hUo, _, H, hH⟩ := hc.cov ⟨z0, hz0⟩
  obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.mp hUo
  haveI : Fintype ↥(p ⁻¹' {(⟨z0, hz0⟩ : Base S)}) := (hc.fib _).fintype
  let σ : ↥(p ⁻¹' {(⟨z0, hz0⟩ : Base S)}) → ℂ → Y := fun i z =>
    if hz : z ∈ t ∧ z ∉ S then ((H.symm (⟨⟨z, hz.2⟩, hz.1⟩, i)) : Y) else (i : Y)
  have hσ : ∀ i z (hz : z ∈ t ∧ z ∉ S), σ i z = ((H.symm (⟨⟨z, hz.2⟩, hz.1⟩, i)) : Y) :=
    fun i z hz => dif_pos hz
  have hpσ : ∀ i z (hz : z ∈ t ∧ z ∉ S), p (σ i z) = ⟨z, hz.2⟩ := by
    intro i z hz
    rw [hσ i z hz, ← hH, H.apply_symm_apply]
  refine ⟨t ∩ Sᶜ, Set.mem_inter hxU hz0, ht.inter hS, _, inferInstance, σ, ?_, ?_⟩
  · intro i
    refine ⟨ht.inter hS, by rw [Set.inter_assoc, Set.compl_inter_self, Set.inter_empty], ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hg : Continuous (fun v : ↥(t ∩ Sᶜ) =>
          ((⟨⟨v.1, v.2.2⟩, v.2.1⟩ : ↥(Subtype.val ⁻¹' t : Set (Base S))), i)) :=
        (Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _).prodMk
          continuous_const
      have he : (t ∩ Sᶜ).domRestrict (σ i) = fun v => ((H.symm (⟨⟨v.1, v.2.2⟩, v.2.1⟩, i)) : Y) := by
        funext v
        exact hσ i v.1 ⟨v.2.1, v.2.2⟩
      rw [he]
      exact continuous_subtype_val.comp (H.symm.continuous.comp hg)
    · intro z hz
      rw [hpσ i z hz]
  · intro z hz c
    have hz' : z ∉ S := hz.2
    have hbij : Set.BijOn (fun i => σ i z) Set.univ (p ⁻¹' {(⟨z, hz'⟩ : Base S)}) := by
      refine ⟨fun i _ => ?_, fun i _ j _ hij => ?_, fun y hy => ?_⟩
      · show p (σ i z) = _
        rw [hpσ i z hz]
      · have hij' : σ i z = σ j z := hij
        rw [hσ i z hz, hσ j z hz] at hij'
        exact (Prod.ext_iff.mp (H.symm.injective (Subtype.ext hij'))).2
      · have hy' : p y = ⟨z, hz'⟩ := hy
        have hyU : y ∈ p ⁻¹' (Subtype.val ⁻¹' t) := by
          show ((p y : Base S) : ℂ) ∈ t
          rw [hy']
          exact hz.1
        refine ⟨(H ⟨y, hyU⟩).2, Set.mem_univ _, ?_⟩
        show σ _ z = y
        rw [hσ _ z hz]
        have hu : (H ⟨y, hyU⟩).1 = ⟨⟨z, hz'⟩, hz.1⟩ := by
          apply Subtype.ext
          rw [hH]
          exact hy'
        have hpair : ((⟨⟨z, hz'⟩, hz.1⟩ : ↥(Subtype.val ⁻¹' t : Set (Base S))), (H ⟨y, hyU⟩).2)
            = H ⟨y, hyU⟩ := Prod.ext hu.symm rfl
        rw [hpair, H.symm_apply_apply]
    have key : ∑ᶠ i ∈ (Set.univ : Set ↥(p ⁻¹' {(⟨z0, hz0⟩ : Base S)})), c (σ i z)
        = ∑ᶠ y ∈ p ⁻¹' {(⟨z, hz'⟩ : Base S)}, c y :=
      finsum_mem_eq_of_bijOn (fun i => σ i z) hbij (fun i _ => rfl)
    unfold trY
    rw [dif_neg hz', ← key, finsum_mem_univ, finsum_eq_sum_of_fintype]

theorem e1_tr_supp (hc : Cov S Y p) {b : Y → ℂ} (hs : HasCompactSupport b) (Φ : Y → ℝ)
    (hΦ : ∀ y, y ∉ tsupport b → Φ y = 0) :
    HasCompactSupport (trY p Φ) ∧ ∀ z ∈ S, trY p Φ =ᶠ[nhds z] fun _ => (0 : ℝ) := by
  have hC : IsCompact ((fun y => ((p y : Base S) : ℂ)) '' tsupport b) :=
    hs.isCompact.image (continuous_subtype_val.comp hc.cov.continuous)
  have hsub : ∀ z, trY p Φ z ≠ 0 → z ∈ (fun y => ((p y : Base S) : ℂ)) '' tsupport b := by
    intro z hz
    unfold trY at hz
    split_ifs at hz with h
    · exact absurd rfl hz
    · obtain ⟨y, hy, hΦy⟩ := exists_ne_zero_of_finsum_mem_ne_zero hz
      have hy' : y ∈ tsupport b := by
        by_contra hn
        exact hΦy (hΦ y hn)
      refine ⟨y, hy', ?_⟩
      show ((p y : Base S) : ℂ) = z
      rw [show p y = ⟨z, h⟩ from hy]
  have hCS : ∀ z ∈ S, z ∉ (fun y => ((p y : Base S) : ℂ)) '' tsupport b := by
    rintro z hzS ⟨y, -, rfl⟩
    exact (p y).2 hzS
  refine ⟨HasCompactSupport.intro hC (fun z hz => ?_), ?_⟩
  · by_contra h
    exact hz (hsub z h)
  · intro z hzS
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds (hCS z hzS)] with w hw
    by_contra h
    exact hw (hsub w h)

theorem e1_tr_contDiff (hc : Cov S Y p) {b : Y → ℂ} (hs : HasCompactSupport b) (Φ : Y → ℝ)
    (hΦ : ∀ y, y ∉ tsupport b → Φ y = 0) {n : WithTop ℕ∞}
    (hloc : ∀ V (σ : ℂ → Y), IsLocSec p V σ → ContDiffOn ℝ n (Φ ∘ σ) V) :
    ContDiff ℝ n (trY p Φ) := by
  obtain ⟨-, h0⟩ := e1_tr_supp hc hs Φ hΦ
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : z ∈ S
  · exact contDiffAt_const.congr_of_eventuallyEq (h0 z hz)
  · obtain ⟨V, hzV, hVo, ι, _, σ, hσ, htr⟩ := e1_local hc z hz
    refine ((ContDiffOn.sum (s := Finset.univ) (f := fun i => Φ ∘ σ i)
      fun i _ => hloc V (σ i) (hσ i)).contDiffAt (hVo.mem_nhds hzV)).congr_of_eventuallyEq ?_
    filter_upwards [hVo.mem_nhds hzV] with w hw
    rw [htr w hw Φ]
    rfl

theorem e1_core (f : ℂ → ℂ) {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    ‖dz f z‖ ^ 2 - ‖dbar f z‖ ^ 2 = fderiv ℝ (reMulImFDeriv f I) z 1 - fderiv ℝ (reMulImFDeriv f 1) z I := by
  have h1 : DifferentiableAt ℝ f z := hf.differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hre : HasFDerivAt (fun w => (f w).re) (reCLM.comp (fderiv ℝ f z)) z :=
    reCLM.hasFDerivAt.comp z h1.hasFDerivAt
  have hv : ∀ v : ℂ, HasFDerivAt (fun w => (fderiv ℝ f w v).im)
      (imCLM.comp ((fderiv ℝ f z).comp (0 : ℂ →L[ℝ] ℂ) + (fderiv ℝ (fderiv ℝ f) z).flip v)) z :=
    fun v => imCLM.hasFDerivAt.comp z (h2.hasFDerivAt.clm_apply (hasFDerivAt_const v z))
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  have eI : fderiv ℝ (reMulImFDeriv f I) z = _ := (hre.mul (hv I)).fderiv
  have e1 : fderiv ℝ (reMulImFDeriv f 1) z = _ := (hre.mul (hv 1)).fderiv
  rw [eI, e1]
  have hs : fderiv ℝ (fderiv ℝ f) z 1 I = fderiv ℝ (fderiv ℝ f) z I 1 := hsymm 1 I
  simp only [dz, dbar, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.zero_apply, map_zero, zero_add, reCLM_apply, imCLM_apply, smul_eq_mul, hs]
  simp [Complex.sq_norm, Complex.normSq_apply, norm_mul, mul_pow]
  ring

theorem e1_int_fderiv {G : ℂ → ℝ} (hG : ContDiff ℝ 1 G) (hGs : HasCompactSupport G) (v : ℂ) :
    Integrable (fun z => fderiv ℝ G z v) ∧ ∫ z, fderiv ℝ G z v = 0 := by
  have hcont : Continuous (fun z => fderiv ℝ G z v) :=
    (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hsupp : HasCompactSupport (fun z => fderiv ℝ G z v) := hGs.fderiv_apply (𝕜 := ℝ) v
  have hint : Integrable (fun z => fderiv ℝ G z v) := hcont.integrable_of_hasCompactSupport hsupp
  refine ⟨hint, ?_⟩
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : ℂ => (1 : ℝ)) (g := G) (v := v) (by simp) (by simpa using hint)
    (by simpa using hG.continuous.integrable_of_hasCompactSupport hGs)
    (fun x _ => differentiableAt_const _) (fun x _ => (hG.differentiable (by norm_num)) x)
  simpa using key

theorem three_le_coe_top_enat : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  first
  | exact_mod_cast (le_top : (3 : ℕ∞) ≤ ⊤)
  | exact WithTop.coe_le_coe.mpr le_top
  | simp

theorem e1_smooth3 {b : Y → ℂ} (hb : SmoothY p b) {V : Set ℂ} {σ : ℂ → Y}
    (h : IsLocSec p V σ) : ContDiffOn ℝ 3 (b ∘ σ) V := (hb V σ h).of_le three_le_coe_top_enat

theorem dzOnCover_eq_dz_comp_of_isCoveringMap (hp : IsCoveringMap p) (b : Y → ℂ) {V : Set ℂ} {σ : ℂ → Y}
    (h : IsLocSec p V σ) {z : ℂ} (hz : z ∈ V) : dzOnCover p b (σ z) = dz (b ∘ σ) z := by
  rw [dzOnCover_eq_localSectionFDeriv, localSectionFDeriv_eq_fderiv_comp hp b h hz] <;> rfl

theorem dbarOnCover_eq_dbar_comp_of_isCoveringMap (hp : IsCoveringMap p) (b : Y → ℂ) {V : Set ℂ} {σ : ℂ → Y}
    (h : IsLocSec p V σ) {z : ℂ} (hz : z ∈ V) : dbarOnCover p b (σ z) = dbar (b ∘ σ) z := by
  rw [dbarOnCover_eq_localSectionFDeriv, localSectionFDeriv_eq_fderiv_comp hp b h hz] <;> rfl

theorem e1_fderiv_cont {b : Y → ℂ} (hb : SmoothY p b) {V : Set ℂ} {σ : ℂ → Y}
    (h : IsLocSec p V σ) (v : ℂ) : ContinuousOn (fun z => fderiv ℝ (b ∘ σ) z v) V :=
  ((e1_smooth3 hb h).continuousOn_fderiv_of_isOpen h.1 (by norm_num)).clm_apply continuousOn_const

theorem contDiffOn_normSq_dzOnCover_comp (hp : IsCoveringMap p) {b : Y → ℂ} (hb : SmoothY p b) {V : Set ℂ}
    {σ : ℂ → Y} (h : IsLocSec p V σ) : ContDiffOn ℝ 0 ((fun y => ‖dzOnCover p b y‖ ^ 2) ∘ σ) V := by
  rw [contDiffOn_zero]
  have h1 := e1_fderiv_cont hb h 1
  have hI := e1_fderiv_cont hb h I
  have hc : ContinuousOn (fun z => ‖(1 / 2 : ℂ) * (fderiv ℝ (b ∘ σ) z 1 - I * fderiv ℝ (b ∘ σ) z I)‖ ^ 2) V :=
    ContinuousOn.pow (ContinuousOn.norm (ContinuousOn.mul continuousOn_const
      (ContinuousOn.sub h1 (ContinuousOn.mul continuousOn_const hI)))) 2
  refine hc.congr ?_
  intro z hz
  show ‖dzOnCover p b (σ z)‖ ^ 2 = _
  rw [dzOnCover_eq_dz_comp_of_isCoveringMap hp b h hz] <;> rfl

theorem contDiffOn_normSq_dbarY_comp (hp : IsCoveringMap p) {b : Y → ℂ} (hb : SmoothY p b) {V : Set ℂ}
    {σ : ℂ → Y} (h : IsLocSec p V σ) : ContDiffOn ℝ 0 ((fun y => ‖dbarOnCover p b y‖ ^ 2) ∘ σ) V := by
  rw [contDiffOn_zero]
  have h1 := e1_fderiv_cont hb h 1
  have hI := e1_fderiv_cont hb h I
  have hc : ContinuousOn (fun z => ‖(1 / 2 : ℂ) * (fderiv ℝ (b ∘ σ) z 1 + I * fderiv ℝ (b ∘ σ) z I)‖ ^ 2) V :=
    ContinuousOn.pow (ContinuousOn.norm (ContinuousOn.mul continuousOn_const
      (ContinuousOn.add h1 (ContinuousOn.mul continuousOn_const hI)))) 2
  refine hc.congr ?_
  intro z hz
  show ‖dbarOnCover p b (σ z)‖ ^ 2 = _
  rw [dbarOnCover_eq_dbar_comp_of_isCoveringMap hp b h hz] <;> rfl

theorem contDiffOn_reMulImDirDeriv_comp (hp : IsCoveringMap p) {b : Y → ℂ} (hb : SmoothY p b) (v : ℂ)
    {V : Set ℂ} {σ : ℂ → Y} (h : IsLocSec p V σ) : ContDiffOn ℝ 1 (reMulImDirDeriv p b v ∘ σ) V := by
  have hf := e1_smooth3 hb h
  have hD : ContDiffOn ℝ 2 (fderiv ℝ (b ∘ σ)) V := hf.fderiv_of_isOpen h.1 (by norm_num)
  have h1 : ContDiffOn ℝ 1 (fun w => ((b ∘ σ) w).re) V :=
    (reCLM.contDiff.comp_contDiffOn hf).of_le (by norm_num)
  have h2 : ContDiffOn ℝ 1 (fun w => (fderiv ℝ (b ∘ σ) w v).im) V :=
    (imCLM.contDiff.comp_contDiffOn (hD.clm_apply contDiffOn_const)).of_le (by norm_num)
  refine (h1.mul h2).congr ?_
  intro z hz
  show (b (σ z)).re * (localSectionFDeriv p b (σ z) v).im = ((b ∘ σ) z).re * (fderiv ℝ (b ∘ σ) z v).im
  rw [localSectionFDeriv_eq_fderiv_comp hp b h hz] <;> rfl

theorem differentiableAt_re_mul_im_deriv {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 3 f z) (v : ℂ) :
    DifferentiableAt ℝ (reMulImFDeriv f v) z := by
  have h : ContDiffAt ℝ 2 (reMulImFDeriv f v) z := by
    unfold reMulImFDeriv
    exact ((reCLM.contDiff.contDiffAt.comp z hf).of_le (by norm_num)).mul
      (imCLM.contDiff.contDiffAt.comp z
        ((hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const))
  exact h.differentiableAt (by norm_num)

theorem e1_main (hc : Cov S Y p) (b : Y → ℂ) (hb : SmoothY p b) (hs : HasCompactSupport b) :
    ∫ z, trY p (fun y => ‖dzOnCover p b y‖ ^ 2) z = ∫ z, trY p (fun y => ‖dbarOnCover p b y‖ ^ 2) z := by
  have hp := hc.cov
  have hDz : ∀ y, y ∉ tsupport b → localSectionFDeriv p b y = 0 := fun y hy => localSectionFDeriv_eq_zero_of_notMem_tsupport b hy
  have hzA : ∀ y, y ∉ tsupport b → ‖dzOnCover p b y‖ ^ 2 = 0 := by
    intro y hy
    rw [dzOnCover_eq_localSectionFDeriv, hDz y hy]
    simp
  have hzB : ∀ y, y ∉ tsupport b → ‖dbarOnCover p b y‖ ^ 2 = 0 := by
    intro y hy
    rw [dbarOnCover_eq_localSectionFDeriv, hDz y hy]
    simp
  have hzP : ∀ v y, y ∉ tsupport b → reMulImDirDeriv p b v y = 0 := by
    intro v y hy
    simp [reMulImDirDeriv, hDz y hy]
  have hB : ContDiff ℝ 0 (trY p fun y => ‖dbarOnCover p b y‖ ^ 2) :=
    e1_tr_contDiff hc hs _ hzB fun V σ h => contDiffOn_normSq_dbarY_comp hp hb h
  have hG : ContDiff ℝ 1 (trY p (reMulImDirDeriv p b I)) :=
    e1_tr_contDiff hc hs _ (hzP I) fun V σ h => contDiffOn_reMulImDirDeriv_comp hp hb I h
  have hH : ContDiff ℝ 1 (trY p (reMulImDirDeriv p b 1)) :=
    e1_tr_contDiff hc hs _ (hzP 1) fun V σ h => contDiffOn_reMulImDirDeriv_comp hp hb 1 h
  have hpt : ∀ z, trY p (fun y => ‖dzOnCover p b y‖ ^ 2) z =
      trY p (fun y => ‖dbarOnCover p b y‖ ^ 2) z +
        (fderiv ℝ (trY p (reMulImDirDeriv p b I)) z 1 - fderiv ℝ (trY p (reMulImDirDeriv p b 1)) z I) := by
    intro z
    by_cases hz : z ∈ S
    · have h1 := (e1_tr_supp hc hs _ (hzP I)).2 z hz
      have h2 := (e1_tr_supp hc hs _ (hzP 1)).2 z hz
      rw [h1.fderiv_eq, h2.fderiv_eq]
      simp [trY, hz]
    · obtain ⟨V, hzV, hVo, ι, _, σ, hσ, htr⟩ := e1_local hc z hz
      have hf : ∀ i, ContDiffAt ℝ 3 (b ∘ σ i) z :=
        fun i => (e1_smooth3 hb (hσ i)).contDiffAt (hVo.mem_nhds hzV)
      have hder : ∀ v, HasFDerivAt (trY p (reMulImDirDeriv p b v))
          (∑ i, fderiv ℝ (reMulImFDeriv (b ∘ σ i) v) z) z := by
        intro v
        have hsum : HasFDerivAt (fun w => ∑ i ∈ Finset.univ, reMulImFDeriv (b ∘ σ i) v w)
            (∑ i ∈ Finset.univ, fderiv ℝ (reMulImFDeriv (b ∘ σ i) v) z) z := by
          first
          | exact HasFDerivAt.fun_sum (fun i _ => (differentiableAt_re_mul_im_deriv (hf i) v).hasFDerivAt)
          | exact HasFDerivAt.sum (fun i _ => (differentiableAt_re_mul_im_deriv (hf i) v).hasFDerivAt)
        refine hsum.congr_of_eventuallyEq ?_
        filter_upwards [hVo.mem_nhds hzV] with w hw
        rw [htr w hw]
        refine Finset.sum_congr rfl fun i _ => ?_
        show (b (σ i w)).re * (localSectionFDeriv p b (σ i w) v).im
          = ((b ∘ σ i) w).re * (fderiv ℝ (b ∘ σ i) w v).im
        rw [localSectionFDeriv_eq_fderiv_comp hp b (hσ i) hw] <;> rfl
      rw [(hder I).fderiv, (hder 1).fderiv, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.sum_apply, htr z hzV, htr z hzV, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      show ‖dzOnCover p b (σ i z)‖ ^ 2 = ‖dbarOnCover p b (σ i z)‖ ^ 2 +
        (fderiv ℝ (reMulImFDeriv (b ∘ σ i) I) z 1 - fderiv ℝ (reMulImFDeriv (b ∘ σ i) 1) z I)
      rw [dzOnCover_eq_dz_comp_of_isCoveringMap hp b (hσ i) hzV, dbarOnCover_eq_dbar_comp_of_isCoveringMap hp b (hσ i) hzV]
      have hc2 := e1_core (b ∘ σ i) ((hf i).of_le (by norm_num))
      linarith
  obtain ⟨iG, zG⟩ := e1_int_fderiv hG (e1_tr_supp hc hs _ (hzP I)).1 1
  obtain ⟨iH, zH⟩ := e1_int_fderiv hH (e1_tr_supp hc hs _ (hzP 1)).1 I
  have iB : Integrable (trY p fun y => ‖dbarOnCover p b y‖ ^ 2) :=
    (contDiff_zero.mp hB).integrable_of_hasCompactSupport (e1_tr_supp hc hs _ hzB).1
  have iD : Integrable (fun z => fderiv ℝ (trY p (reMulImDirDeriv p b I)) z 1
      - fderiv ℝ (trY p (reMulImDirDeriv p b 1)) z I) := iG.sub iH
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add iB iD,
    integral_sub iG iH, zG, zH]
  simp

end E1aux

theorem energy {S : Set ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Base S} (hc : Cov S Y p)
    (b : Y → ℂ) (hb : SmoothY p b) (hs : HasCompactSupport b) :
    ∫ z, trY p (fun y => ‖dzOnCover p b y‖ ^ 2) z = ∫ z, trY p (fun y => ‖dbarOnCover p b y‖ ^ 2) z := by
  exact e1_main hc b hb hs

end NonPolarizableAndCovers

end
