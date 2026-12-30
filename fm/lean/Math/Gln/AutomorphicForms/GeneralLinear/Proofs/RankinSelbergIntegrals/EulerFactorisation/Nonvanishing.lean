import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerFactorisation.RationalInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerFactorisationNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_mod → ReductionTheory.St_vol → MellinIntegralSlabBound →
    UnipotentCompactSetClopen → LogDetSmallNearIdentity → FirstFactorTorusTranslate → TorusTranslationIntegrability → GaugeBoundedProductIntegral → RamifiedIntegralOfTestFamily := by
  intro _ _ hcmp _ hmat hom _ hvol hmel hnks hlnd0 hendS hendT hendI k _ _ _ m κ R hm hκ hR
  have hRκ : 0 < R + κ := by linarith
  obtain ⟨δ, hδdef⟩ : ∃ d : ℝ, d = 1 / (5 * (R + κ)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδ5 : (R + κ) * δ = 1 / 5 := by rw [hδdef]; field_simp
  have hδ2 : δ < 2 := by
    rw [hδdef, div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨ε0, hε0, hlnd⟩ := hlnd0 k m δ hδ
  refine ⟨min ε0 (1 / 4), lt_min hε0 (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  intro t ε' Kb M₀ K W₀ β hε' hW₀ hβ
  obtain ⟨cv, A, hcv, hvolk⟩ := hvol k m
  have hε''0 : 0 < min ε' (1 / 2) := lt_min hε' (by norm_num)
  have hW : 0 < ‖W₀‖ := norm_pos_iff.2 hW₀
  refine ⟨cv * min ε' (1 / 2) ^ A * (3 * ‖W₀‖ * β / 40), A, by positivity, Nat.cast_nonneg _, ?_⟩
  intro S ε₁ M M' a b b₀ hε₁ hMd hF hb hβb hbσ hbinv hmeas hinvZ hinvN
  obtain ⟨N, hN⟩ : ∃ N : Set (G k m), N = {g | ∀ v ∉ S, NK v g} := ⟨_, rfl⟩
  rw [← hN]
  have hmemN : ∀ g, g ∈ N ↔ ∀ v ∉ S, NK v g := by intro g; rw [hN]; rfl
  have MA := hmat (Ad k) m
  have Mk := hmat k m
  have Mv : ∀ v : Pl k, MatApi (v.adicCompletion k) m := fun v => hmat _ m
  have hNm : MeasurableSet N := by rw [hN]; exact (hnks k m S).isClosed.measurableSet
  have hlc : Continuous (lnd : G k m → ℝ) := (hom k m).lnd.1
  have hFm : Measurable fun g : G k m => a 0 (dg t * g) * b (dg t * g) :=
    hmeas.comp (continuous_const_mul (dg t)).measurable
  have hE : ∀ s : ℂ, Measurable fun g : G k m => exp ((s - κ) * (lnd g : ℂ)) := fun s =>
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hlc))).measurable
  have hsupp : ∀ g ∈ N, a 0 (dg t * g) = 0 ∨ ∃ σ, ∃ r : ℝ, Near (S : Set (Pl k)) ε₁ M σ ∧ lnd g = lnd σ ∧ 0 ≤ r ∧
      a 0 (dg t * σ) = r * W₀ ∧ ‖a 0 (dg t * g)‖ = ‖a 0 (dg t * σ)‖ ∧
      a 0 (dg t * g) * b (dg t * g) = a 0 (dg t * σ) * b (dg t * σ) := fun g hg =>
    hendS k m S t ε₁ ε' M M' M₀ K W₀ a b hF hbinv hinvZ hinvN g ((hmemN g).1 hg)
  have hδlnd : ∀ σ : G k m, Near (S : Set (Pl k)) ε₁ M σ → |lnd σ| ≤ δ := fun σ hσ =>
    hlnd _ M σ (near_mono hσ (hε₁.trans (min_le_left _ _)))
  have hsmall : ∀ g ∈ N, a 0 (dg t * g) ≠ 0 → |lnd g| ≤ δ := by
    intro g hg h
    rcases hsupp g hg with h0 | ⟨σ, r, hσ, hl, -⟩
    · exact absurd h0 h
    · rw [hl]; exact hδlnd σ hσ
  obtain ⟨CI, hCI⟩ := hendI k m κ R M₀ K Kb hm hκ
  have hs₁re : κ + m < (((κ + m + 1 : ℝ)) : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hI1 := (hCI (a 0) b hF.ga hb hmeas hinvN).1 _ hs₁re
  have hT : Integrable (fun g => a 0 (dg t * g) * b (dg t * g) *
      exp ((((κ + m + 1 : ℝ) : ℂ) - κ) * lnd g)) (qm k m 0) :=
    ((hendT k m (fun g => a 0 g * b g) t _ hmeas hinvZ).1).1 hI1
  have hdom : ∀ s : ℂ, Integrable (fun g => a 0 (dg t * g) * b (dg t * g) * exp ((s - κ) * lnd g))
      ((qm k m 0).restrict N) := by
    intro s
    refine ((hT.integrableOn (s := N)).norm.const_mul (Real.exp (‖s - ((κ + m + 1 : ℝ) : ℂ)‖ * δ))).mono'
      (hFm.mul (hE s)).aestronglyMeasurable ?_
    rw [ae_restrict_iff' hNm]
    refine ae_of_all _ fun g hg => ?_
    simp only [norm_mul, norm_exp_mul]
    by_cases h0 : a 0 (dg t * g) = 0
    · simp [h0]
    have hx := hsmall g hg h0
    have h1 : |s.re - (((κ + m + 1 : ℝ)) : ℂ).re| ≤ ‖s - ((κ + m + 1 : ℝ) : ℂ)‖ := by
      rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    have h3 : (s.re - (((κ + m + 1 : ℝ)) : ℂ).re) * lnd g ≤ ‖s - ((κ + m + 1 : ℝ) : ℂ)‖ * δ := by
      have h5 := le_abs_self ((s.re - (((κ + m + 1 : ℝ)) : ℂ).re) * lnd g)
      rw [abs_mul] at h5
      nlinarith [mul_le_mul h1 hx (abs_nonneg _) (norm_nonneg _)]
    have h4 : Real.exp ((s.re - κ) * lnd g) ≤ Real.exp (‖s - ((κ + m + 1 : ℝ) : ℂ)‖ * δ) *
        Real.exp (((((κ + m + 1 : ℝ)) : ℂ).re - κ) * lnd g) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have hX := mul_nonneg (norm_nonneg (a 0 (dg t * g))) (norm_nonneg (b (dg t * g)))
    calc ‖a 0 (dg t * g)‖ * ‖b (dg t * g)‖ * Real.exp ((s.re - κ) * lnd g)
        ≤ ‖a 0 (dg t * g)‖ * ‖b (dg t * g)‖ * (Real.exp (‖s - ((κ + m + 1 : ℝ) : ℂ)‖ * δ) *
          Real.exp (((((κ + m + 1 : ℝ)) : ℂ).re - κ) * lnd g)) := mul_le_mul_of_nonneg_left h4 hX
      _ = _ := by ring
  have hpos : ∀ s : ℂ, ‖s‖ < R → 0 < (s + ((R + 1 : ℝ) : ℂ)).re := by
    intro s hs
    rw [Complex.add_re, Complex.ofReal_re]
    have := Complex.abs_re_le_norm s
    linarith [neg_abs_le s.re]
  have hF'int := hdom (-((R + 1 : ℝ) : ℂ))
  have hmel' := hmel (G k m) ((qm k m 0).restrict N)
    (fun g => a 0 (dg t * g) * b (dg t * g) * exp ((-((R + 1 : ℝ) : ℂ) - κ) * lnd g)) (fun g => lnd g - 2)
    (∫⁻ g, ‖a 0 (dg t * g) * b (dg t * g) * exp ((-((R + 1 : ℝ) : ℂ) - κ) * lnd g)‖ₑ ∂(qm k m 0).restrict N).toReal
    hF'int.aestronglyMeasurable (hlc.measurable.sub_const 2) ENNReal.toReal_nonneg (fun x _ => by
      rw [ENNReal.ofReal_toReal hF'int.2.ne]; exact setLIntegral_le_lintegral _ _)
  have heq : ∀ s : ℂ, ∫ g in N, a 0 (dg t * g) * b (dg t * g) * exp ((s - κ) * lnd g) ∂qm k m 0 =
      exp (2 * (s + ((R + 1 : ℝ) : ℂ))) * ∫ g in {g | lnd g - 2 < 0},
        a 0 (dg t * g) * b (dg t * g) * exp ((-((R + 1 : ℝ) : ℂ) - κ) * lnd g) *
          exp ((s + ((R + 1 : ℝ) : ℂ)) * ((lnd g - 2 : ℝ) : ℂ)) ∂(qm k m 0).restrict N := by
    intro s
    have hpt : ∀ g : G k m, a 0 (dg t * g) * b (dg t * g) * exp ((-((R + 1 : ℝ) : ℂ) - κ) * lnd g) *
        exp ((s + ((R + 1 : ℝ) : ℂ)) * ((lnd g - 2 : ℝ) : ℂ)) =
        exp (-(2 * (s + ((R + 1 : ℝ) : ℂ)))) * (a 0 (dg t * g) * b (dg t * g) * exp ((s - κ) * lnd g)) := by
      intro g
      have e : (-((R + 1 : ℝ) : ℂ) - κ) * (lnd g : ℂ) + (s + ((R + 1 : ℝ) : ℂ)) * ((lnd g : ℂ) - 2) =
          -(2 * (s + ((R + 1 : ℝ) : ℂ))) + (s - κ) * (lnd g : ℂ) := by ring
      push_cast
      rw [mul_assoc, ← Complex.exp_add]
      push_cast at e
      rw [e, Complex.exp_add]; ring
    simp_rw [hpt]
    rw [integral_const_mul, ← mul_assoc, ← Complex.exp_add,
      show 2 * (s + ((R + 1 : ℝ) : ℂ)) + -(2 * (s + ((R + 1 : ℝ) : ℂ))) = 0 by ring, Complex.exp_zero, one_mul]
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    rw [ae_restrict_iff' hNm]
    refine ae_of_all _ fun g hg hg2 => ?_
    by_cases h0 : a 0 (dg t * g) = 0
    · simp [h0]
    · exfalso; apply hg2
      have := hsmall g hg h0
      show lnd g - 2 < 0
      linarith [le_abs_self (lnd g)]
  have hdiff : DifferentiableOn ℂ (fun s => exp (2 * (s + ((R + 1 : ℝ) : ℂ))) * ∫ g in {g | lnd g - 2 < 0},
        a 0 (dg t * g) * b (dg t * g) * exp ((-((R + 1 : ℝ) : ℂ) - κ) * lnd g) *
          exp ((s + ((R + 1 : ℝ) : ℂ)) * ((lnd g - 2 : ℝ) : ℂ)) ∂(qm k m 0).restrict N) {s | ‖s‖ < R} := by
    refine DifferentiableOn.mul ?_ ?_
    · exact (Complex.differentiable_exp.comp ((differentiable_id.add_const _).const_mul _)).differentiableOn
    · exact hmel'.1.comp (differentiable_id.add_const _).differentiableOn (fun s hs => hpos s hs)
  refine ⟨hdiff.congr fun s _ => heq s, fun s hs => ?_⟩
  have hb₀ : b₀ ≠ 0 := by intro h; rw [h, norm_zero] at hβb; linarith
  have hb₀n : 0 < ‖b₀‖ := norm_pos_iff.2 hb₀
  have hZ : W₀ * b₀ ≠ 0 := mul_ne_zero hW₀ hb₀
  have hZn : 0 < ‖W₀ * b₀‖ := norm_pos_iff.2 hZ
  have hPW : ∀ g ∈ N, ‖a 0 (dg t * g) * b (dg t * g)‖ ≤
      5 * ‖W₀ * b₀‖ * (a 0 (dg t * g) * b (dg t * g) * exp ((s - κ) * lnd g) / (W₀ * b₀)).re := by
    intro g hg
    rcases hsupp g hg with h0 | ⟨σ, r, hσ, hl, hr, hWr, -, hab⟩
    · simp [h0]
    have hx : |lnd g| ≤ δ := hl ▸ hδlnd σ hσ
    have hw : ‖(s - κ) * (lnd g : ℂ)‖ ≤ 1 / 5 := (norm_w_le hκ hs hx).trans_eq hδ5
    have hbb := hbσ σ hσ
    have hz : ‖(b (dg t * σ) - b₀) / b₀‖ ≤ 1 / 4 := by
      rw [norm_div, div_le_iff₀ hb₀n]; linarith
    have e : a 0 (dg t * g) * b (dg t * g) * exp ((s - κ) * lnd g) / (W₀ * b₀) =
        (r : ℂ) * ((1 + (b (dg t * σ) - b₀) / b₀) * exp ((s - κ) * lnd g)) := by
      rw [hab, hWr]; field_simp; ring
    have hre := re_lb hz hw
    have hbn : ‖b (dg t * σ)‖ ≤ 5 / 4 * ‖b₀‖ := by
      have := norm_sub_norm_le (b (dg t * σ)) b₀; linarith
    have hnF : ‖a 0 (dg t * g) * b (dg t * g)‖ = r * ‖W₀‖ * ‖b (dg t * σ)‖ := by
      rw [hab, norm_mul, hWr, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    rw [e, Complex.re_ofReal_mul, hnF, norm_mul W₀ b₀]
    calc r * ‖W₀‖ * ‖b (dg t * σ)‖ ≤ r * ‖W₀‖ * (5 / 4 * ‖b₀‖) :=
          mul_le_mul_of_nonneg_left hbn (by positivity)
      _ = 5 * (‖W₀‖ * ‖b₀‖) * (r * (1 / 4)) := by ring
      _ ≤ 5 * (‖W₀‖ * ‖b₀‖) * (r * ((1 + (b (dg t * σ) - b₀) / b₀) * exp ((s - κ) * lnd g)).re) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hre hr) (by positivity)
  obtain ⟨c₂, hc₂def⟩ : ∃ c : ℝ, c = 8 / (3 * ‖W₀‖ * β) := ⟨_, rfl⟩
  have hc₂ : 0 < c₂ := by rw [hc₂def]; positivity
  have hLB : ∀ y : G k m, Near Set.univ (min ε' (1 / 2)) M' y → y ∈ N ∧ 1 ≤ c₂ * ‖a 0 (dg t * y) * b (dg t * y)‖ := by
    intro y hy
    have hyN : y ∈ N := (hmemN y).2 fun v _ => ⟨1, uni_one, by rw [one_mul]; exact (hy.2.2 v).1⟩
    refine ⟨hyN, ?_⟩
    obtain ⟨yS, x, rfl, hyS, hx⟩ := near_split (hcmp k m) hMd hy
    have hlow := hF.low yS (near_mono hyS (min_le_left _ _))
    have hkin : a 0 (dg t * (yS * x)) = a 0 (dg t * yS) := by rw [← mul_assoc]; exact hF.kin x _ hx
    rcases hsupp _ hyN with h0 | ⟨σ, r, hσ, -, -, -, hn, hab⟩
    · rw [hkin] at h0; rw [h0, norm_zero] at hlow; linarith
    have hbb := hbσ σ hσ
    have hb3 : 3 / 4 * β ≤ ‖b (dg t * σ)‖ := by
      have := norm_sub_norm_le b₀ (b (dg t * σ)); rw [norm_sub_rev] at this; linarith
    rw [hab, norm_mul, ← hn, hkin]
    have hm1 : ‖W₀‖ / 2 * (3 / 4 * β) ≤ ‖a 0 (dg t * yS)‖ * ‖b (dg t * σ)‖ :=
      mul_le_mul hlow hb3 (by positivity) (norm_nonneg _)
    have hone : c₂ * (‖W₀‖ / 2 * (3 / 4 * β)) = 1 := by rw [hc₂def]; field_simp; ring
    calc (1 : ℝ) = c₂ * (‖W₀‖ / 2 * (3 / 4 * β)) := hone.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hm1 hc₂.le
  obtain ⟨f, hfdef⟩ : ∃ f : G k m → ℝ≥0∞,
      f = N.indicator fun g => ENNReal.ofReal (c₂ * ‖a 0 (dg t * g) * b (dg t * g)‖) := ⟨_, rfl⟩
  have hfm : Measurable f := by
    rw [hfdef]; exact (ENNReal.measurable_ofReal.comp (measurable_const.mul hFm.norm)).indicator hNm
  have hfQ : IsInvariantRationalUnipotentFromRow 0 f := by
    intro γ g hγ
    have e1 : a 0 (dg t * (rat γ * g)) * b (dg t * (rat γ * g)) = a 0 (dg t * g) * b (dg t * g) :=
      inv_rat Mk MA t hinvZ hγ g
    have e2 : rat γ * g ∈ N ↔ g ∈ N := by rw [hmemN, hmemN]; exact unipotent_mul_compact_rational_mul_iff Mk MA Mv S hγ g
    rw [hfdef]
    by_cases hg : g ∈ N
    · rw [Set.indicator_of_mem (e2.2 hg), Set.indicator_of_mem hg, e1]
    · rw [Set.indicator_of_notMem (fun h => hg (e2.1 h)), Set.indicator_of_notMem hg]
  have hMu : IsModulus₂ Set.univ M' := ⟨hMd.1, hMd.2.1, fun v hv => absurd (Set.mem_univ v) hv⟩
  have hV := ((hvolk (min ε' (1 / 2)) M' hε''0 (min_le_right _ _) hMu).2.2) f hfm hfQ (fun y hy => by
    rw [hfdef, Set.indicator_of_mem (hLB y hy).1]; exact ENNReal.one_le_ofReal.2 (hLB y hy).2)
  have hint := (hdom s).div_const (W₀ * b₀)
  have hnn : 0 ≤ᵐ[(qm k m 0).restrict N] fun g => 5 * ‖W₀ * b₀‖ * c₂ *
      (a 0 (dg t * g) * b (dg t * g) * exp ((s - κ) * lnd g) / (W₀ * b₀)).re := by
    rw [EventuallyLE, ae_restrict_iff' hNm]
    refine ae_of_all _ fun g hg => ?_
    have := hPW g hg
    have h0 : 0 ≤ 5 * ‖W₀ * b₀‖ * (a 0 (dg t * g) * b (dg t * g) * exp ((s - κ) * lnd g) / (W₀ * b₀)).re :=
      (norm_nonneg _).trans this
    show 0 ≤ 5 * ‖W₀ * b₀‖ * c₂ * _
    nlinarith
  have step1 : ∫⁻ g, f g ∂qm k m 0 ≤ ENNReal.ofReal (∫ g in N, 5 * ‖W₀ * b₀‖ * c₂ *
      (a 0 (dg t * g) * b (dg t * g) * exp ((s - κ) * lnd g) / (W₀ * b₀)).re ∂qm k m 0) := by
    have hri : Integrable (fun g => 5 * ‖W₀ * b₀‖ * c₂ *
        (a 0 (dg t * g) * b (dg t * g) * exp ((s - κ) * lnd g) / (W₀ * b₀)).re) ((qm k m 0).restrict N) :=
      (hint.re).const_mul _
    rw [ofReal_integral_eq_lintegral_ofReal hri hnn, hfdef, lintegral_indicator hNm]
    refine lintegral_mono_ae ?_
    rw [ae_restrict_iff' hNm]
    refine ae_of_all _ fun g hg => ENNReal.ofReal_le_ofReal ?_
    have := hPW g hg
    calc c₂ * ‖a 0 (dg t * g) * b (dg t * g)‖ ≤ c₂ * (5 * ‖W₀ * b₀‖ *
        (a 0 (dg t * g) * b (dg t * g) * exp ((s - κ) * lnd g) / (W₀ * b₀)).re) :=
          mul_le_mul_of_nonneg_left this hc₂.le
      _ = _ := by ring
  have step2 : ∫ g in N, 5 * ‖W₀ * b₀‖ * c₂ *
      (a 0 (dg t * g) * b (dg t * g) * exp ((s - κ) * lnd g) / (W₀ * b₀)).re ∂qm k m 0 =
      5 * ‖W₀ * b₀‖ * c₂ * ((∫ g in N, a 0 (dg t * g) * b (dg t * g) * exp ((s - κ) * lnd g) ∂qm k m 0) /
        (W₀ * b₀)).re := by
    rw [integral_const_mul, ← integral_div]
    congr 1
    exact integral_re hint
  rw [step2] at step1
  have hX := ((ENNReal.ofReal_le_ofReal_iff' ).1 (hV.trans step1)).resolve_right (by
    have : 0 < cv * min ε' (1 / 2) ^ A * Real.exp (A * ln M') := by positivity
    linarith)
  set I := ∫ g in N, a 0 (dg t * g) * b (dg t * g) * exp ((s - κ) * lnd g) ∂qm k m 0
  have hre : (I / (W₀ * b₀)).re ≤ ‖I‖ / ‖W₀ * b₀‖ := (Complex.re_le_norm _).trans_eq (norm_div _ _)
  have hX2 : cv * min ε' (1 / 2) ^ A * Real.exp (A * ln M') ≤ 5 * c₂ * ‖I‖ := by
    calc _ ≤ 5 * ‖W₀ * b₀‖ * c₂ * (I / (W₀ * b₀)).re := hX
      _ ≤ 5 * ‖W₀ * b₀‖ * c₂ * (‖I‖ / ‖W₀ * b₀‖) := mul_le_mul_of_nonneg_left hre (by positivity)
      _ = 5 * c₂ * ‖I‖ := by field_simp
  calc cv * min ε' (1 / 2) ^ A * (3 * ‖W₀‖ * β / 40) * Real.exp (A * ln M')
      = (cv * min ε' (1 / 2) ^ A * Real.exp (A * ln M')) * (3 * ‖W₀‖ * β / 40) := by ring
    _ ≤ (5 * c₂ * ‖I‖) * (3 * ‖W₀‖ * β / 40) := mul_le_mul_of_nonneg_right hX2 (by positivity)
    _ = ‖I‖ := by rw [hc₂def]; field_simp; ring

end GeneralLinearForms.Proofs₂.EulerFactorisationNonvanishing
