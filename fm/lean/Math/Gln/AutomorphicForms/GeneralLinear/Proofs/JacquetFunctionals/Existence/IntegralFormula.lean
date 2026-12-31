import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.InductiveStep

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetFunctionalIntegralFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜]

lemma nN_val {n : ℕ} (x : {p : Fin n × Fin n // p.1 < p.2} → 𝕜) (a b : Fin n) :
    (nN x).val a b = if a = b then 1 else if h : a < b then x ⟨(a, b), h⟩ else 0 := by
  have hu : IsUnit (of fun a b : Fin n => if a = b then (1 : 𝕜) else if h : a < b then x ⟨(a, b), h⟩ else 0) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
    · simp
    · intro i j hij
      have h1 : ¬ i = j := fun e => by subst e; exact lt_irrefl _ hij
      have h2 : ¬ i < j := fun e => lt_asymm e hij
      simp [h1, h2]
  unfold nN gm
  rw [dif_pos hu]
  rfl

lemma longWeyl_mul_apply₂ {n : ℕ} (g : GL (Fin n) 𝕜) (a b : Fin n) : (wl n * g).val a b = g.val (Fin.rev a) b := by
  simp [wl, Matrix.mul_apply, Matrix.one_apply]

lemma exists_entryBound₅ {n : ℕ} (g : GL (Fin n) 𝕜) : ∃ C, HasEntriesBoundedBy C g := by
  refine ⟨∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖), fun a b => ?_⟩
  have h : ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) :=
    calc ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ b', (‖g.val a b'‖ + ‖g.inv a b'‖) :=
          Finset.single_le_sum (f := fun b' => ‖g.val a b'‖ + ‖g.inv a b'‖) (fun _ _ => by positivity) (Finset.mem_univ b)
      _ ≤ _ := Finset.single_le_sum (f := fun a' => ∑ b', (‖g.val a' b'‖ + ‖g.inv a' b'‖)) (fun _ _ => by positivity) (Finset.mem_univ a)
  exact ⟨le_trans (le_add_of_nonneg_right (norm_nonneg _)) h, le_trans (le_add_of_nonneg_left (norm_nonneg _)) h⟩

def rr {n : ℕ} (x : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → 𝕜) : ℝ := nv (wl (n + 1) * nN x)

lemma firstRowNormSq_eq_sum {n : ℕ} (x : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → 𝕜) :
    rr x = ∑ k : Fin (n + 1), ‖(if (0 : Fin (n + 1)) = k then (1 : 𝕜) else if h : 0 < k then x ⟨(0, k), h⟩ else 0)‖ ^ 2 := by
  unfold rr nv
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [longWeyl_mul_apply₂, Fin.rev_last, nN_val]

lemma one_le_firstRowNormSq {n : ℕ} (x : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → 𝕜) : 1 ≤ rr x := by
  rw [firstRowNormSq_eq_sum]
  have := Finset.single_le_sum (f := fun k : Fin (n + 1) => ‖(if (0 : Fin (n + 1)) = k then (1 : 𝕜) else if h : 0 < k then x ⟨(0, k), h⟩ else 0)‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ (0 : Fin (n + 1)))
  simpa using this

lemma measurable_firstRowNormSq [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ} : Measurable (rr (𝕜 := 𝕜) (n := n)) := by
  have : rr (𝕜 := 𝕜) (n := n) = fun x => ∑ k : Fin (n + 1), ‖(if (0 : Fin (n + 1)) = k then (1 : 𝕜) else if h : 0 < k then x ⟨(0, k), h⟩ else 0)‖ ^ 2 :=
    funext firstRowNormSq_eq_sum
  rw [this]
  refine Finset.measurable_sum _ fun k _ => ?_
  by_cases h0 : (0 : Fin (n + 1)) = k
  · simp [h0]
  · by_cases h1 : 0 < k
    · simp only [h0, h1, if_false, dif_pos]
      exact ((measurable_pi_apply _).norm).pow_const 2
    · simp [h0, h1]

def aa {n : ℕ} (x : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → 𝕜) : ℝ := (dd 𝕜 : ℝ) / 2 * Real.log (rr x)

lemma zero_le_aa {n : ℕ} (x : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → 𝕜) : 0 ≤ aa x :=
  mul_nonneg (by positivity) (Real.log_nonneg (one_le_firstRowNormSq x))

lemma norm_exp_le {n : ℕ} (x : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → 𝕜) (s : ℂ) (hs : 0 ≤ s.re) : ‖exp (-s * (aa x : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have : (-s * (aa x : ℂ)).re = -(s.re * aa x) := by simp
  rw [this]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs (zero_le_aa x)))

theorem main : St_k2 → ExponentListShiftRules → St_flat → LastRowNormIwasawa → St_hint → JacquetFunctionalDecay → FirstRowIntegralEqJacquetIntegral → ExtendedFunctionalEntire → ExtendedFunctionalEqJacquetIntegral := by
  intro hk2 hlst hflat htn hhint hJb hJint hXhol
  intro 𝕜 _ _ _ μ n c ι _ w k p l l' hSD hc hS hl hX L f hf hint
  set v : Fin (n + 1) → ℂ := Pi.single (Fin.last n) (-1) with hv
  obtain ⟨F, hHS, hF0, hFII, hFf⟩ := hflat 𝕜 (n + 1) L v f hf
  have hK : ∀ s x, F s (wl (n + 1) * nN x) = f (wl (n + 1) * nN x) * exp (-s * (aa x : ℂ)) := by
    intro s x
    obtain ⟨C, hC⟩ := exists_entryBound₅ (wl (n + 1) * nN x : GL (Fin (n + 1)) 𝕜)
    obtain ⟨y, t, o, hy, ho, hg, -⟩ := (hk2 𝕜 (n + 1)).2.2 _ C hC
    have h1 := hFf s y t o hy ho
    have h2 := htn 𝕜 n y t o hy ho
    rw [← hg] at h1 h2
    rw [h1]
    congr 1
    rw [Finset.prod_eq_single (Fin.last n)]
    · have h3 : Real.log (md (t (Fin.last n)).val) = aa x := by
        unfold aa rr md
        rw [h2, Real.log_pow, Real.log_pow]
        push_cast
        ring
      unfold mp
      rw [h3, hv]
      simp
    · intro b _ hb
      unfold mp
      simp [hv, Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  set h : ({p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → 𝕜) → ℂ := fun x => f (wl (n + 1) * nN x) * ek (-(c * sup 0 (nN x))) with hh
  set H : ({p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → 𝕜) → ℂ → ℂ := fun x s => h x * exp (-s * (aa x : ℂ)) with hH
  have hFH : ∀ s x, F s (wl (n + 1) * nN x) * ek (-(c * sup 0 (nN x))) = H x s := by
    intro s x; rw [hK]; simp only [hH, hh]; ring
  have hmeas : ∀ s, AEStronglyMeasurable (fun x => H x s) (Measure.pi fun _ => μ) := by
    intro s
    refine hint.aestronglyMeasurable.mul (Measurable.aestronglyMeasurable ?_)
    have : Measurable (aa (𝕜 := 𝕜) (n := n)) := (measurable_firstRowNormSq.log).const_mul _
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp this).const_mul _)
  have hbd : ∀ s : ℂ, 0 ≤ s.re → ∀ x, ‖H x s‖ ≤ ‖h x‖ := by
    intro s hs x
    simp only [hH, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_exp_le x s hs)
  have hHint : ∀ s : ℂ, 0 ≤ s.re → Integrable (fun x => H x s) (Measure.pi fun _ => μ) := fun s hs =>
    hint.mono (hmeas s) (Filter.Eventually.of_forall (hbd s hs))
  set φ₁ : ℂ → ℂ := fun s => l' (auxiliaryItem₄ L (s • v)) (F s) with hφ₁
  set φ₂ : ℂ → ℂ := fun s => ∫ x, H x s ∂(Measure.pi fun _ => μ) with hφ₂
  have hd1 : Differentiable ℂ φ₁ := hXhol 𝕜 μ n c ι w k p l l' hSD hc hS hl hX L v F hHS.1 hFII
  have hd2 : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ φ₂ s := by
    intro s₀ hs₀
    have hball : ∀ s ∈ Metric.ball s₀ s₀.re, 0 ≤ s.re := by
      intro s hs
      have h1 : |(s - s₀).re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
      have h2 : ‖s - s₀‖ < s₀.re := by simpa [dist_eq_norm] using hs
      have h3 := (abs_le.mp h1).1
      simp only [Complex.sub_re] at h3
      linarith
    refine hhint _ (Measure.pi fun _ => μ) H (fun x => ‖h x‖) s₀ s₀.re hs₀ hint.norm (fun s _ => hmeas s) (fun x => ?_) (fun x s hs => hbd s (hball s hs) x)
    have : Differentiable ℂ (H x) := by
      simp only [hH]
      fun_prop
    exact this.differentiableOn
  obtain ⟨N, C, a₀, hG⟩ := hJb 𝕜 μ n c l hl L 0 (DegreeMulRankAddOne 𝕜 n)
  have hGd : Gd l L 0 a₀ := ⟨N, C, hG⟩
  have hfar : ∀ s : ℂ, 0 ≤ s.re → (L.getD n 0).2.re + a₀ ≤ s.re → φ₁ s = φ₂ s := by
    intro s hs0 hs
    have hget := (hlst (n + 1) L (s • v) 0 0 0).2.1
    have hNr : IsNearExponentList n L 0 (auxiliaryItem₄ L (s • v)) := by
      intro i hi
      have := hget ⟨i, by omega⟩
      simp only at this
      rw [this]
      have hne : (⟨i, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
        intro e; have := congrArg Fin.val e; simp at this; omega
      simp [hv, Pi.single_apply, hne]
    have hlast := hget (Fin.last n)
    simp only [Fin.val_last] at hlast
    have hcond : ((auxiliaryItem₄ L (s • v)).getD n 0).2.re + a₀ ≤ ((0 : ℕ) : ℝ) / dd 𝕜 := by
      rw [hlast]
      have hv1 : (s • v) (Fin.last n) = -s := by simp [hv]
      show ((L.getD n 0).2 + (s • v) (Fin.last n)).re + a₀ ≤ _
      rw [hv1]
      simp only [Complex.add_re, Complex.neg_re, Nat.cast_zero, zero_div]
      linarith
    have e1 := hX.2 L 0 a₀ hGd _ hNr 0 hcond (F s) (hFII s)
    have e2 := hJint 𝕜 μ n c l hSD hl (auxiliaryItem₄ L (s • v)) (F s) (hFII s) (by
      simp only [hFH]; exact hHint s hs0)
    simp only [hφ₁, hφ₂]
    rw [e1]
    show FirstRowIntegral μ c (l (auxiliaryItem₄ L (s • v))) (F s) = _
    rw [e2]
    unfold UnipotentIntegral₂
    simp only [hFH]
  have hUo : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hA1 : AnalyticOnNhd ℂ φ₁ {s : ℂ | 0 < s.re} := hd1.differentiableOn.analyticOnNhd hUo
  have hA2 : AnalyticOnNhd ℂ φ₂ {s : ℂ | 0 < s.re} :=
    DifferentiableOn.analyticOnNhd (fun s hs => (hd2 s hs).differentiableWithinAt) hUo
  set σ : ℝ := max 0 ((L.getD n 0).2.re + a₀) with hσ
  have hz0 : ((σ + 1 : ℝ) : ℂ) ∈ {s : ℂ | 0 < s.re} := by
    show 0 < ((σ + 1 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    have := le_max_left 0 ((L.getD n 0).2.re + a₀)
    linarith
  have hev : φ₁ =ᶠ[𝓝 ((σ + 1 : ℝ) : ℂ)] φ₂ := by
    have hO : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hO.mem_nhds (by simp : ((σ + 1 : ℝ) : ℂ) ∈ {s : ℂ | σ < s.re})] with s hs
    have hs' : σ < s.re := hs
    exact hfar s (le_trans (le_max_left _ _) hs'.le) (le_trans (le_max_right _ _) hs'.le)
  have hEq := hA1.eqOn_of_preconnected_of_eventuallyEq hA2 hUc hz0 hev
  have T1 : Tendsto (fun t : ℝ => φ₁ (t : ℂ)) (𝓝[>] 0) (𝓝 (φ₁ 0)) := by
    have := ((hd1.continuous.comp Complex.continuous_ofReal).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simp only [Function.comp_def, Complex.ofReal_zero] at this
    exact this
  have T2 : Tendsto (fun t : ℝ => φ₂ (t : ℂ)) (𝓝[>] 0) (𝓝 (φ₂ 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖h x‖) (Filter.Eventually.of_forall fun t => hmeas _) ?_ hint.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Filter.Eventually.of_forall (hbd _ (by simpa using (le_of_lt ht)))
    · refine Filter.Eventually.of_forall fun x => ?_
      have hc' : Continuous fun t : ℝ => H x (t : ℂ) := by
        simp only [hH]
        fun_prop
      have := (hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
  have hE : (fun t : ℝ => φ₁ (t : ℂ)) =ᶠ[𝓝[>] 0] fun t : ℝ => φ₂ (t : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hEq (by simpa using ht)
  have h0 : φ₁ 0 = φ₂ 0 := tendsto_nhds_unique (T1.congr' hE) T2
  have e3 : φ₁ 0 = l' L f := by
    simp only [hφ₁, zero_smul, hF0]
    exact (congrArg (fun m => m f) (hX.1 L)).symm
  have e4 : φ₂ 0 = UnipotentIntegral₂ μ fun y => f (wl (n + 1) * y) * ek (-(c * sup 0 y)) := by
    simp only [hφ₂, hH, hh]
    unfold UnipotentIntegral₂
    simp
  rw [← e3, h0, e4]

end GeneralLinearForms.Proofs₂.JacquetFunctionalIntegralFormula
