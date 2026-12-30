import Gln.AnabelianGeometry.RiemannExistence.PuncturedPlaneCoverings

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Complex Metric Filter Topology
open scoped Classical

namespace IneqAux

variable {S : Set ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Base S}

theorem one_le_top' : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)

theorem base_open (hc : Cov S Y p) : IsOpenEmbedding (Subtype.val : Base S → ℂ) :=
  (hc.fin.isClosed.isOpen_compl).isOpenEmbedding_subtypeVal

theorem exists_sec (hc : Cov S Y p) (y : Y) :
    ∃ V s, IsLocSec p V s ∧ ((p y : Base S) : ℂ) ∈ V ∧ s (p y) = y ∧
      (∀ᶠ y' in 𝓝 y, s (p y') = y') ∧
      (∀ V' s', IsLocSec p V' s' → ((p y : Base S) : ℂ) ∈ V' → s' (p y) = y →
        s' =ᶠ[𝓝 ((p y : Base S) : ℂ)] s) := by
  have hemb := base_open hc
  have : Nonempty (Base S) := ⟨p y⟩
  obtain ⟨e, hye, hpe⟩ := hc.cov.isLocalHomeomorph y
  set E := e.trans (hemb.toOpenPartialHomeomorph Subtype.val) with hE
  have hEapp : ∀ x, E x = ((p x : Base S) : ℂ) := by
    intro x
    rw [hE, OpenPartialHomeomorph.coe_trans, hemb.toOpenPartialHomeomorph_apply, hpe]
    rfl
  have hEsrc : E.source = e.source := by
    rw [hE, OpenPartialHomeomorph.trans_source, hemb.toOpenPartialHomeomorph_source]
    simp
  have hyE : y ∈ E.source := hEsrc ▸ hye
  have hsec : IsLocSec p E.target E.symm := by
    refine ⟨E.open_target, ?_, E.continuousOn_symm, ?_⟩
    · ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz hzS
      have h1 : z ∈ (hemb.toOpenPartialHomeomorph Subtype.val).target := by
        rw [hE, OpenPartialHomeomorph.trans_target] at hz
        exact hz.1
      rw [hemb.toOpenPartialHomeomorph_target] at h1
      obtain ⟨x, rfl⟩ := h1
      exact x.2 hzS
    · intro z hz
      rw [← hEapp]
      exact E.right_inv hz
  refine ⟨E.target, E.symm, hsec, ?_, ?_, ?_, ?_⟩
  · rw [← hEapp]; exact E.map_source hyE
  · rw [← hEapp]; exact E.left_inv hyE
  · filter_upwards [E.open_source.mem_nhds hyE] with y' hy'
    rw [← hEapp]; exact E.left_inv hy'
  · intro V' s' hs' hV' hs'y
    have hcont : ContinuousAt s' ((p y : Base S) : ℂ) :=
      hs'.2.2.1.continuousAt (hs'.1.mem_nhds hV')
    have h1 : ∀ᶠ w in 𝓝 ((p y : Base S) : ℂ), s' w ∈ E.source :=
      hcont.preimage_mem_nhds (by rw [hs'y]; exact E.open_source.mem_nhds hyE)
    filter_upwards [h1, hs'.1.mem_nhds hV'] with w hw hwV
    have hEw : E (s' w) = w := by rw [hEapp]; exact hs'.2.2.2 w hwV
    calc s' w = E.symm (E (s' w)) := (E.left_inv hw).symm
      _ = E.symm w := by rw [hEw]

theorem dbarOnCover_and_dzOnCover_eq_comp_section (hc : Cov S Y p) (b : Y → ℂ) {V : Set ℂ} {s : ℂ → Y} (hs : IsLocSec p V s)
    {w : ℂ} (hw : w ∈ V) :
    dbarOnCover p b (s w) = dbar (b ∘ s) w ∧ dzOnCover p b (s w) = dz (b ∘ s) w := by
  have hpw : ((p (s w) : Base S) : ℂ) = w := hs.2.2.2 w hw
  obtain ⟨V0, s0, hs0, hV0, hs0y, -, huniq⟩ := exists_sec hc (s w)
  have hagree : ∀ V' s', IsLocSec p V' s' → ((p (s w) : Base S) : ℂ) ∈ V' →
      s' (p (s w)) = s w → b ∘ s' =ᶠ[𝓝 ((p (s w) : Base S) : ℂ)] b ∘ s := by
    intro V' s' hs' hV' hs'y
    have h1 := huniq V' s' hs' hV' hs'y
    have h2 := huniq V s hs (by rw [hpw]; exact hw) (by rw [hpw])
    filter_upwards [h1, h2] with z hz1 hz2
    simp only [Function.comp, hz1, hz2]
  have hex : ∃ V s', IsLocSec p V s' ∧ ((p (s w) : Base S) : ℂ) ∈ V ∧ s' (p (s w)) = s w :=
    ⟨V, s, hs, by rw [hpw]; exact hw, by rw [hpw]⟩
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (Classical.choose_spec hex)
  have hf : fderiv ℝ (b ∘ Classical.choose (Classical.choose_spec hex)) ((p (s w) : Base S) : ℂ) =
      fderiv ℝ (b ∘ s) ((p (s w) : Base S) : ℂ) := by
    exact (hagree _ _ h1 h2 h3).fderiv_eq
  constructor
  · rw [dbarOnCover, dif_pos hex]
    simp only [dbar]
    rw [hf, hpw]
  · rw [dzOnCover, dif_pos hex]
    simp only [dz]
    rw [hf, hpw]

theorem dbar_and_dz_id_mul {g : ℂ → ℂ} {w : ℂ} (hg : DifferentiableAt ℝ g w) :
    dbar (fun z => z * g z) w = w * dbar g w ∧ dz (fun z => z * g z) w = g w + w * dz g w := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) w).mul hg.hasFDerivAt
  have hf : fderiv ℝ (fun z => z * g z) w = w • fderiv ℝ g w + g w • ContinuousLinearMap.id ℝ ℂ :=
    h.fderiv
  simp only [dbar, dz, hf, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  constructor
  · linear_combination (1 / 2 * g w) * Complex.I_mul_I
  · linear_combination (-(1 / 2) * g w) * Complex.I_mul_I

theorem dbarOnCover_and_dzOnCover_proj_mul (hc : Cov S Y p) {b : Y → ℂ} (hb : SmoothY p b) (y : Y) :
    dbarOnCover p (fun y => ((p y : Base S) : ℂ) * b y) y = ((p y : Base S) : ℂ) * dbarOnCover p b y ∧
    dzOnCover p (fun y => ((p y : Base S) : ℂ) * b y) y = b y + ((p y : Base S) : ℂ) * dzOnCover p b y := by
  obtain ⟨V, s, hs, hV, hsy, -, -⟩ := exists_sec hc y
  have h1 := dbarOnCover_and_dzOnCover_eq_comp_section hc (fun y => ((p y : Base S) : ℂ) * b y) hs hV
  have h2 := dbarOnCover_and_dzOnCover_eq_comp_section hc b hs hV
  rw [hsy] at h1 h2
  have heq : (fun y => ((p y : Base S) : ℂ) * b y) ∘ s =ᶠ[𝓝 ((p y : Base S) : ℂ)]
      fun z => z * (b ∘ s) z := by
    filter_upwards [hs.1.mem_nhds hV] with z hz
    simp only [Function.comp]
    rw [hs.2.2.2 z hz]
  have hd : DifferentiableAt ℝ (b ∘ s) ((p y : Base S) : ℂ) :=
    ((hb V s hs).contDiffAt (hs.1.mem_nhds hV)).differentiableAt (by simp)
  have hm := dbar_and_dz_id_mul hd
  have e1 : dbar ((fun y => ((p y : Base S) : ℂ) * b y) ∘ s) ((p y : Base S) : ℂ) =
      dbar (fun z => z * (b ∘ s) z) ((p y : Base S) : ℂ) := by
    simp only [dbar, heq.fderiv_eq]
  have e2 : dz ((fun y => ((p y : Base S) : ℂ) * b y) ∘ s) ((p y : Base S) : ℂ) =
      dz (fun z => z * (b ∘ s) z) ((p y : Base S) : ℂ) := by
    simp only [dz, heq.fderiv_eq]
  rw [h1.1, h1.2, h2.1, h2.2, e1, e2, hm.1, hm.2]
  refine ⟨rfl, ?_⟩
  simp only [Function.comp, hsy]

theorem smooth_mul {a : Y → ℂ} (ha : SmoothY p a) :
    SmoothY p (fun y => ((p y : Base S) : ℂ) * a y) := by
  intro V s hs
  have : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => z * (a ∘ s) z) V :=
    contDiffOn_id.mul (ha V s hs)
  refine this.congr fun z hz => ?_
  simp only [Function.comp]
  rw [hs.2.2.2 z hz]

theorem dzOnCover_and_dbarOnCover_eq_zero_of_notMem_tsupport (hc : Cov S Y p) {b : Y → ℂ} {y : Y} (hy : y ∉ tsupport b) :
    dzOnCover p b y = 0 ∧ dbarOnCover p b y = 0 := by
  obtain ⟨V, s, hs, hV, hsy, -, -⟩ := exists_sec hc y
  have hz : b ∘ s =ᶠ[𝓝 ((p y : Base S) : ℂ)] fun _ => (0 : ℂ) := by
    have hcont : ContinuousAt s ((p y : Base S) : ℂ) := hs.2.2.1.continuousAt (hs.1.mem_nhds hV)
    have : (tsupport b)ᶜ ∈ 𝓝 (s (p y)) := by
      rw [hsy]; exact (isClosed_tsupport b).isOpen_compl.mem_nhds hy
    filter_upwards [hcont.preimage_mem_nhds this] with w hw
    show b (s w) = 0
    exact image_eq_zero_of_notMem_tsupport hw
  have h := dbarOnCover_and_dzOnCover_eq_comp_section hc b hs hV
  rw [hsy] at h
  rw [h.1, h.2]
  simp only [dz, dbar, hz.fderiv_eq]
  simp

theorem continuousAt_dz_and_dbar {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f V) {w : ℂ} (hw : w ∈ V) :
    ContinuousAt (dz f) w ∧ ContinuousAt (dbar f) w := by
  have h2 : ContinuousAt (fderiv ℝ f) w :=
    (hf.continuousOn_fderiv_of_isOpen hV one_le_top').continuousAt (hV.mem_nhds hw)
  have a1 : ContinuousAt (fun z => fderiv ℝ f z 1) w := h2.clm_apply continuousAt_const
  have aI : ContinuousAt (fun z => fderiv ℝ f z I) w := h2.clm_apply continuousAt_const
  exact ⟨continuousAt_const.mul (a1.sub (continuousAt_const.mul aI)),
    continuousAt_const.mul (a1.add (continuousAt_const.mul aI))⟩

theorem continuous_dzOnCover_and_dbarOnCover (hc : Cov S Y p) {b : Y → ℂ} (hb : SmoothY p b) :
    Continuous b ∧ Continuous (dzOnCover p b) ∧ Continuous (dbarOnCover p b) := by
  have hpc : Continuous (fun y' => ((p y' : Base S) : ℂ)) :=
    continuous_subtype_val.comp hc.cov.continuous
  have key : ∀ y, ContinuousAt b y ∧ ContinuousAt (dzOnCover p b) y ∧ ContinuousAt (dbarOnCover p b) y := by
    intro y
    obtain ⟨V, s, hs, hV, hsy, hev, -⟩ := exists_sec hc y
    have hVn : V ∈ 𝓝 ((p y : Base S) : ℂ) := hs.1.mem_nhds hV
    have hbs : ContinuousAt (b ∘ s) ((p y : Base S) : ℂ) :=
      (hb V s hs).continuousOn.continuousAt hVn
    have hev2 : ∀ᶠ y' in 𝓝 y, s (p y') = y' ∧ ((p y' : Base S) : ℂ) ∈ V :=
      hev.and (hpc.continuousAt.preimage_mem_nhds hVn)
    have hd := continuousAt_dz_and_dbar hs.1 (hb V s hs) hV
    have hpy : ContinuousAt (fun y' => ((p y' : Base S) : ℂ)) y := hpc.continuousAt
    refine ⟨(ContinuousAt.comp (g := b ∘ s) (f := fun y' => ((p y' : Base S) : ℂ)) hbs hpy).congr ?_,
      (ContinuousAt.comp (g := dz (b ∘ s)) (f := fun y' => ((p y' : Base S) : ℂ)) hd.1 hpy).congr ?_,
      (ContinuousAt.comp (g := dbar (b ∘ s)) (f := fun y' => ((p y' : Base S) : ℂ)) hd.2 hpy).congr ?_⟩
    · filter_upwards [hev2] with y' hy'
      simp only [Function.comp, hy'.1]
    · filter_upwards [hev2] with y' hy'
      have := (dbarOnCover_and_dzOnCover_eq_comp_section hc b hs hy'.2).2
      rw [hy'.1] at this
      simp only [Function.comp, this]
    · filter_upwards [hev2] with y' hy'
      have := (dbarOnCover_and_dzOnCover_eq_comp_section hc b hs hy'.2).1
      rw [hy'.1] at this
      simp only [Function.comp, this]
  exact ⟨continuous_iff_continuousAt.2 fun y => (key y).1,
    continuous_iff_continuousAt.2 fun y => (key y).2.1,
    continuous_iff_continuousAt.2 fun y => (key y).2.2⟩

theorem trY_eq_sum_fibre (hc : Cov S Y p) (F : Y → ℝ) (z : ℂ) (h : z ∉ S) :
    trY p F z = ∑ y ∈ (hc.fib ⟨z, h⟩).toFinset, F y := by
  rw [trY, dif_neg h, finsum_mem_eq_finite_toFinset_sum _ (hc.fib ⟨z, h⟩)]

theorem trY_nonneg (hc : Cov S Y p) {f : Y → ℝ} (hf : ∀ y, 0 ≤ f y) (z : ℂ) : 0 ≤ trY p f z := by
  by_cases h : z ∈ S
  · simp [trY, h]
  · rw [trY_eq_sum_fibre hc f z h]
    exact Finset.sum_nonneg fun y _ => hf y

theorem trY_norm_proj_sq_mul (hc : Cov S Y p) (f : Y → ℝ) (z : ℂ) :
    trY p (fun y => ‖((p y : Base S) : ℂ)‖ ^ 2 * f y) z = ‖z‖ ^ 2 * trY p f z := by
  by_cases h : z ∈ S
  · simp [trY, h]
  · rw [trY_eq_sum_fibre hc _ z h, trY_eq_sum_fibre hc f z h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Set.Finite.mem_toFinset] at hy
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy
    rw [hy]

theorem trY_le_linear_combination (hc : Cov S Y p) {f g k : Y → ℝ} {c d : ℝ} (z : ℂ)
    (hle : ∀ y, ((p y : Base S) : ℂ) = z → f y ≤ c * g y + d * k y) :
    trY p f z ≤ c * trY p g z + d * trY p k z := by
  by_cases h : z ∈ S
  · simp [trY, h]
  · rw [trY_eq_sum_fibre hc f z h, trY_eq_sum_fibre hc g z h, trY_eq_sum_fibre hc k z h, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y hy => hle y ?_
    rw [Set.Finite.mem_toFinset] at hy
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy
    rw [hy]

theorem continuous_and_hasCompactSupport_trY (hc : Cov S Y p) {F : Y → ℝ} (hF : Continuous F) (hFs : HasCompactSupport F) :
    Continuous (trY p F) ∧ HasCompactSupport (trY p F) := by
  have hpc : Continuous (fun y => ((p y : Base S) : ℂ)) :=
    continuous_subtype_val.comp hc.cov.continuous
  set K : Set ℂ := (fun y => ((p y : Base S) : ℂ)) '' tsupport F with hK
  have hKc : IsCompact K := hFs.image hpc
  have hzero : ∀ z ∉ K, trY p F z = 0 := by
    intro z hz
    by_cases h : z ∈ S
    · simp [trY, h]
    · rw [trY_eq_sum_fibre hc F z h]
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [Set.Finite.mem_toFinset] at hy
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy
      by_contra hne
      exact hz ⟨y, subset_tsupport F hne, by show ((p y : Base S) : ℂ) = z; rw [hy]⟩
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_, HasCompactSupport.intro hKc hzero⟩
  by_cases hzK : z ∈ K
  · have hzS : z ∉ S := by
      obtain ⟨y, -, rfl⟩ := hzK
      exact (p y).2
    obtain ⟨x, rfl⟩ : ∃ x : Base S, (x : ℂ) = z := ⟨⟨z, hzS⟩, rfl⟩
    obtain ⟨-, U, hxU, hUo, -, H, hH⟩ := hc.cov x
    haveI : Fintype ↑(p ⁻¹' {x}) := (hc.fib x).fintype
    have hp : ∀ q : U × ↑(p ⁻¹' {x}), p (H.symm q : Y) = (q.1 : Base S) := by
      intro q
      have := hH (H.symm q)
      rw [H.apply_symm_apply] at this
      exact this.symm
    have hT : ∀ u : U, trY p F ((u : Base S) : ℂ) = ∑ i, F (H.symm (u, i) : Y) := by
      intro u
      have hb : ∑ᶠ i ∈ (Set.univ : Set ↑(p ⁻¹' {x})), F (H.symm (u, i) : Y) =
          ∑ᶠ y ∈ p ⁻¹' {(u : Base S)}, F y := by
        refine finsum_mem_eq_of_bijOn (fun i => (H.symm (u, i) : Y))
          ⟨fun i _ => ?_, fun i _ j _ hij => ?_, fun y hy => ?_⟩ (fun _ _ => rfl)
        · simp only [Set.mem_preimage, Set.mem_singleton_iff]
          rw [hp]
        · have := H.symm.injective (Subtype.val_injective hij)
          simpa using this
        · simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy
          have hyU : y ∈ p ⁻¹' U := by
            show p y ∈ U
            rw [hy]
            exact u.2
          refine ⟨(H ⟨y, hyU⟩).2, Set.mem_univ _, ?_⟩
          have h1 : (H ⟨y, hyU⟩).1 = u := Subtype.ext (by rw [hH]; exact hy)
          have h2 : (u, (H ⟨y, hyU⟩).2) = H ⟨y, hyU⟩ := by rw [← h1]
          simp only
          rw [h2, H.symm_apply_apply]
      rw [trY, dif_neg (u : Base S).2]
      change ∑ᶠ y ∈ p ⁻¹' {(u : Base S)}, F y = _
      rw [← hb, finsum_mem_univ, finsum_eq_sum_of_fintype]
    have hgc : Continuous (fun u : U => trY p F ((u : Base S) : ℂ)) := by
      have e : (fun u : U => trY p F ((u : Base S) : ℂ)) = fun u => ∑ i, F (H.symm (u, i) : Y) :=
        funext hT
      rw [e]
      exact continuous_finsetSum _ fun i _ => hF.comp (continuous_subtype_val.comp
        (H.symm.continuous.comp (continuous_id.prodMk continuous_const)))
    have hj : IsOpenEmbedding (fun u : U => ((u : Base S) : ℂ)) :=
      (base_open hc).comp hUo.isOpenEmbedding_subtypeVal
    exact (hj.continuousAt_iff (g := trY p F) (x := ⟨x, hxU⟩)).1 hgc.continuousAt
  · have hev : ∀ᶠ w in 𝓝 z, (0 : ℝ) = trY p F w := by
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hzK] with w hw
      exact (hzero w hw).symm
    exact continuousAt_const.congr hev

theorem ineq_of_energy (hc : Cov S Y p)
    (henergy : ∀ b : Y → ℂ, SmoothY p b → HasCompactSupport b →
      ∫ z, trY p (fun y => ‖dzOnCover p b y‖ ^ 2) z = ∫ z, trY p (fun y => ‖dbarOnCover p b y‖ ^ 2) z)
    (a : Y → ℂ) (ha : SmoothY p a) (hs : HasCompactSupport a) (R : ℝ) (hR : 0 ≤ R) :
    Integrable (fun z : ℂ => (1 + ‖(z : ℂ)‖ ^ 2) * trY p (fun y => ‖dbarOnCover p a y‖ ^ 2) z) ∧
    ∫ z in closedBall (0 : ℂ) R, trY p (fun y => ‖a y‖ ^ 2) z ≤
      (1 + R) ^ 2 * ∫ z, (1 + ‖(z : ℂ)‖ ^ 2) * trY p (fun y => ‖dbarOnCover p a y‖ ^ 2) z := by
  have hza : SmoothY p (fun y => ((p y : Base S) : ℂ) * a y) := smooth_mul ha
  have hzac : HasCompactSupport (fun y => ((p y : Base S) : ℂ) * a y) := hs.mul_left
  have htr : ∀ {G : Y → ℂ}, Continuous G → HasCompactSupport G →
      Continuous (trY p (fun y => ‖G y‖ ^ 2)) ∧ HasCompactSupport (trY p (fun y => ‖G y‖ ^ 2)) := by
    intro G hG hGs
    exact continuous_and_hasCompactSupport_trY hc ((continuous_norm.comp hG).pow 2)
      (hGs.comp_left (g := fun x : ℂ => ‖x‖ ^ 2) (by simp))
  have hdsupp : ∀ {b : Y → ℂ}, HasCompactSupport b →
      HasCompactSupport (dzOnCover p b) ∧ HasCompactSupport (dbarOnCover p b) := by
    intro b hb
    constructor
    · refine hb.mono' fun y hy => ?_
      by_contra h
      exact hy (dzOnCover_and_dbarOnCover_eq_zero_of_notMem_tsupport hc h).1
    · refine hb.mono' fun y hy => ?_
      by_contra h
      exact hy (dzOnCover_and_dbarOnCover_eq_zero_of_notMem_tsupport hc h).2
  obtain ⟨-, hdza, -⟩ := continuous_dzOnCover_and_dbarOnCover hc hza
  obtain ⟨-, hda, hdba⟩ := continuous_dzOnCover_and_dbarOnCover hc ha
  have tX := htr hdba (hdsupp hs).2
  have tA := htr hda (hdsupp hs).1
  have tZ := htr hdza (hdsupp hzac).1
  have hnn : ∀ (G : Y → ℂ) (z : ℂ), 0 ≤ trY p (fun y => ‖G y‖ ^ 2) z :=
    fun G z => trY_nonneg hc (fun y => sq_nonneg _) z
  have eA := henergy a ha hs
  have eZ := henergy _ hza hzac
  have hZX : ∀ z, trY p (fun y => ‖dbarOnCover p (fun y => ((p y : Base S) : ℂ) * a y) y‖ ^ 2) z =
      ‖z‖ ^ 2 * trY p (fun y => ‖dbarOnCover p a y‖ ^ 2) z := by
    intro z
    rw [← trY_norm_proj_sq_mul hc]
    refine congrArg (fun f => trY p f z) (funext fun y => ?_)
    rw [(dbarOnCover_and_dzOnCover_proj_mul hc ha y).1, norm_mul, mul_pow]
  simp only [hZX] at eZ
  set X := trY p (fun y => ‖dbarOnCover p a y‖ ^ 2) with hX
  set A := trY p (fun y => ‖dzOnCover p a y‖ ^ 2) with hA
  set Z := trY p (fun y => ‖dzOnCover p (fun y => ((p y : Base S) : ℂ) * a y) y‖ ^ 2) with hZ
  have iX : Integrable X := tX.1.integrable_of_hasCompactSupport tX.2
  have iA : Integrable A := tA.1.integrable_of_hasCompactSupport tA.2
  have iZ : Integrable Z := tZ.1.integrable_of_hasCompactSupport tZ.2
  have iX2 : Integrable (fun z : ℂ => ‖z‖ ^ 2 * X z) :=
    ((continuous_norm.pow 2).mul tX.1).integrable_of_hasCompactSupport tX.2.mul_left
  have iX1 : Integrable (fun z : ℂ => (1 + ‖z‖ ^ 2) * X z) :=
    ((continuous_const.add (continuous_norm.pow 2)).mul tX.1).integrable_of_hasCompactSupport
      tX.2.mul_left
  refine ⟨iX1, ?_⟩
  have hpt : ∀ z ∈ closedBall (0 : ℂ) R,
      trY p (fun y => ‖a y‖ ^ 2) z ≤ (1 + R) * Z z + (R * (1 + R)) * A z := by
    intro z hz
    rw [hZ, hA]
    apply trY_le_linear_combination hc
    intro y hy
    have hyR : ‖((p y : Base S) : ℂ)‖ ≤ R := by
      rw [hy]
      simpa using hz
    have hdec := (dbarOnCover_and_dzOnCover_proj_mul hc ha y).2
    have ha' : a y = dzOnCover p (fun y => ((p y : Base S) : ℂ) * a y) y -
        ((p y : Base S) : ℂ) * dzOnCover p a y := by
      rw [hdec]; ring
    have h1 : ‖a y‖ ≤ ‖dzOnCover p (fun y => ((p y : Base S) : ℂ) * a y) y‖ + R * ‖dzOnCover p a y‖ := by
      rw [ha']
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      gcongr
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [mul_nonneg hR (sq_nonneg (‖dzOnCover p (fun y => ((p y : Base S) : ℂ) * a y) y‖ -
      ‖dzOnCover p a y‖))]
  have hR1 : (0 : ℝ) ≤ 1 + R := by linarith
  have iG : Integrable (fun z => (1 + R) * Z z + (R * (1 + R)) * A z) :=
    (iZ.const_mul _).add (iA.const_mul _)
  have hG0 : ∀ z, 0 ≤ (1 + R) * Z z + (R * (1 + R)) * A z := fun z =>
    add_nonneg (mul_nonneg hR1 (hnn _ z)) (mul_nonneg (mul_nonneg hR hR1) (hnn _ z))
  have step1 : ∫ z in closedBall (0 : ℂ) R, trY p (fun y => ‖a y‖ ^ 2) z ≤
      ∫ z in closedBall (0 : ℂ) R, ((1 + R) * Z z + (R * (1 + R)) * A z) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => hnn a z) iG.integrableOn
      (ae_restrict_of_forall_mem measurableSet_closedBall hpt)
  have step2 : ∫ z in closedBall (0 : ℂ) R, ((1 + R) * Z z + (R * (1 + R)) * A z) ≤
      ∫ z, ((1 + R) * Z z + (R * (1 + R)) * A z) :=
    setIntegral_le_integral iG (Filter.Eventually.of_forall hG0)
  have step3 : ∫ z, ((1 + R) * Z z + (R * (1 + R)) * A z) =
      (1 + R) * (∫ z, ‖z‖ ^ 2 * X z) + (R * (1 + R)) * (∫ z, X z) := by
    rw [integral_add (iZ.const_mul _) (iA.const_mul _), integral_const_mul, integral_const_mul,
      eZ, eA]
  have step4 : ∫ z, (1 + ‖z‖ ^ 2) * X z = (∫ z, X z) + (∫ z, ‖z‖ ^ 2 * X z) := by
    rw [← integral_add iX iX2]
    congr 1
    funext z
    ring
  have hXi : 0 ≤ ∫ z, X z := integral_nonneg fun z => hnn _ z
  have hX2i : 0 ≤ ∫ z, ‖z‖ ^ 2 * X z :=
    integral_nonneg fun z => mul_nonneg (by positivity) (hnn _ z)
  rw [step4]
  nlinarith [mul_nonneg hR1 hXi, mul_nonneg (mul_nonneg hR hR1) hX2i]

end IneqAux

end NonPolarizableAndCovers

end
