import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Steps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Main.Top

open GeneralLinearForms.Proofs₂.LocalIntegralOneSide in
theorem Side.one : ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) φ M, InCuspidalClass f φ → ‖pv v M.val‖ < 1 → IsSimpleVector v M φ → ∃ c : ℝ, 0 < c ∧ ∀ (χ : (Ad k)ˣ →* ℂ) (ζ : ℂ) (Γ : G k f.n → ℂ) (w : ℂ), IsChar χ → IsUnramifiedWithValueAt χ v ζ →
  Measurable Γ → (∀ y x, Γ (y * finitePlaceEmbedding v x) = Γ y) → (f.n : ℝ) ≤ w.re → ∀ Ψ ∈ TsF (v.adicCompletion k) f.n, IsCongruenceBiInvariant v (pv v M.val) Ψ →
  Integrable (fun y : G k f.n => Ψ (gv v y).val * Γ y * exp (w.re * lnd y)) Measure.haar →
  ∫ y, Ψ (gv v y).val * Γ y * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar =
    c * (∑' e : ℤ, ζ ^ e * qe v f.n (w - (f.n - 1) / 2) e * tc v μ Ψ φ e) * ∫ y in CongruenceSetAt v f.n (pv v M.val), Γ y * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar := by
  intro k _ _ _ v μ _ f φ M hφ hM hS
  have Bs := adelic_analysis_basis_statement k
  have C := adelicAnalysis_aux_three_holds k f.n
  have ht0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  obtain ⟨ω, hω, hA⟩ := s_LocalZetaFunction_St_cau k f φ {v} hφ
  have Aφ := hA φ (self_mem_span_translates C φ)
  have PI := s_LocalZetaFunction_St_pi k f.n ω φ φ φ f.pos hω Aφ Aφ Aφ
  obtain ⟨cf, -⟩ := id hφ
  have hP : TranslatedInnerProduct φ φ 1 ≠ 0 := fun e => cf.ne (PI.2.2.2.2.1 e)
  obtain ⟨c₁, hc₁, hone⟩ := s_LocalZetaFunction_haarSplitsAtOnePlace k v f.n μ (pv v M.val) ht0 hM.le
  have re : ((TranslatedInnerProduct φ φ 1).re : ℂ) = TranslatedInnerProduct φ φ 1 := conj_eq_iff_re.1 (by simpa using PI.2.2.1 1)
  refine ⟨c₁ / (TranslatedInnerProduct φ φ 1).re, div_pos hc₁ (PI.2.2.2.1.lt_of_ne fun e => hP (by rw [← re, ← e]; rfl)), fun χ ζ Γ w hχ hζ hΓm hΓ hw Ψ hΨ hBi hInt => ?_⟩
  have Lφ := (s_LocalZetaFunction_levelIffLocalLevel k v f.n M φ).1 hS.1
  have LΦ := Phi_lev Bs Lφ hζ
  obtain ⟨cP, CP, hCP⟩ := PI.1
  have bΦ : ∀ h : G k f.n, ‖TranslatedInnerProduct φ φ h * χ (GeneralLinearGroup.det h)‖ ≤ CP := fun h => by rw [norm_mul, hχ.abs, mul_one]; exact hCP h
  have cΦ : Continuous fun h : G k f.n => TranslatedInnerProduct φ φ h * χ (GeneralLinearGroup.det h) := cP.mul (hχ.cont.comp det_cont)
  have cl : Continuous (lnd : G k f.n → ℝ) := GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.continuous_logDet₃ adelic_analysis_logarithm_statement
  have hH : Integrable (fun y : G k f.n => Ψ (gv v y).val * Γ y * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y)) Measure.haar := by
    have c2 : Continuous fun y : G k f.n => TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y) * exp (((w.im * lnd y : ℝ) : ℂ) * I) :=
      cΦ.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul cl)).mul continuous_const))
    have := hInt.bdd_mul (c := CP) c2.aestronglyMeasurable (.of_forall fun y => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact bΦ y)
    refine this.congr (.of_forall fun y => ?_)
    have e : exp (w * lnd y) = exp (w.re * lnd y) * exp (((w.im * lnd y : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1
      conv_lhs => rw [← Complex.re_add_im w]
      push_cast; ring
    beta_reduce
    rw [e]; ring
  rw [hone _ hH]
  have key : ∀ y ∈ CongruenceSetAt v f.n (pv v M.val), (∫ x, ex0 (fun z => Ψ (gv v (y * finitePlaceEmbedding v z)).val * Γ (y * finitePlaceEmbedding v z) * (TranslatedInnerProduct φ φ (y * finitePlaceEmbedding v z) * χ (GeneralLinearGroup.det (y * finitePlaceEmbedding v z))) * exp (w * lnd (y * finitePlaceEmbedding v z))) x *
      ((‖(of x).det‖ ^ f.n)⁻¹ : ℝ) ∂muM μ f.n f.n) = Γ y * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) * ((∑' e : ℤ, ζ ^ e * qe v f.n (w - (f.n - 1) / 2) e * tc v μ Ψ φ e) / TranslatedInnerProduct φ φ 1) := by
    intro y hy
    rw [inner C adelicAnalysis_aux_three_holds adelic_analysis_logarithm_statement μ (fun g : G k f.n => TranslatedInnerProduct φ φ g * χ (GeneralLinearGroup.det g)) Γ hΓ w hBi hy]
    have hre : ((f.n : ℝ) + 1) / 2 ≤ (w - ((f.n : ℂ) - 1) / 2).re := by
      have : (w - ((f.n : ℂ) - 1) / 2).re = w.re - ((f.n : ℝ) - 1) / 2 := by simp
      rw [this]; linarith
    have ser := (s_LocalZetaFunction_St_ser k v f.n μ _ (finitePlaceEmbedding v) _ (pv v M.val) CP ht0 LΦ bΦ Ψ hΨ).2 (w - ((f.n : ℂ) - 1) / 2) y hre
    rw [← ser.tsum_eq]
    have t1 : ∀ e : ℤ, exp (-(w - ((f.n : ℂ) - 1) / 2 - (f.n + 1) / 2) * e * Real.log (q v)) * LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) (fun g : G k f.n => TranslatedInnerProduct φ φ g * χ (GeneralLinearGroup.det g)) y =
        ζ ^ e * qe v f.n (w - (f.n - 1) / 2) e * tc v μ Ψ φ e * (χ (GeneralLinearGroup.det y) * TranslatedInnerProduct φ φ y / TranslatedInnerProduct φ φ 1) := by
      intro e
      rw [innerIntegral_matrixCoefficient Bs adelicAnalysis_aux_three_holds s_LocalZetaFunction_truncatedOperatorFiniteSum s_LocalZetaFunction_integralOperatorLevel s_LocalZetaFunction_levelIffLocalLevel s_LocalZetaFunction_St_pi s_LocalZetaFunction_St_schur μ f hφ hM hS ω hω hA hP hζ hΨ hBi e hy]
      unfold qe
      ring
    rw [tsum_congr t1, tsum_mul_right]
    ring
  rw [setIntegral_congr_fun (congruenceAtPlace_measurableSet C _) key, integral_mul_const, ofReal_div, re]
  ring

open GeneralLinearForms.Proofs₂.LocalZetaInductionOnPlaces in
theorem s_side : St_side := by
  intro k _ _ _ V μ f φ M hμ hcl
  induction V using Finset.induction_on with
  | empty =>
    intro _ _
    refine ⟨1, one_pos, ?_⟩
    intro χ ζ Γ w _ _ _ _ _ Ψ _ _
    simp only [localDomain_empty, Finset.prod_empty, one_mul, ofReal_one, Measure.restrict_univ]
  | insert u V hu ih =>
    intro h1 h2
    obtain ⟨c', hc', H'⟩ := ih (fun x hx => h1 x (Finset.mem_insert_of_mem hx)) (fun x hx => h2 x (Finset.mem_insert_of_mem hx))
    have := hμ u
    have mu := Finset.mem_insert_self u V
    obtain ⟨c0, hc0, H0⟩ := Side.one k u (μ u) f φ M hcl (h1 u mu) (h2 u mu)
    refine ⟨c0 * c', mul_pos hc0 hc', ?_⟩
    intro χ ζ Γ w hχ hζ hΓ hinv hw Ψ hΨ hint
    have C := adelicAnalysis_aux_three_holds k f.n
    have hne : ∀ x ∈ V, x ≠ u := fun x hx e => hu (e ▸ hx)
    have mA : MeasurableSet (CongruenceSetAt u f.n (pv u M.val) : Set (G k f.n)) := GeneralLinearForms.Proofs₂.LocalIntegralOneSide.congruenceAtPlace_measurableSet C _
    have A := H0 χ (ζ u) (fun y => (∏ x ∈ V, Ψ x (gv x y).val) * Γ y) w hχ (hζ u mu)
      ((continuous_finsetProd _ fun x hx => psi_cont C x (hΨ x (Finset.mem_insert_of_mem hx)).1).measurable.mul hΓ)
      (fun y x => by
        rw [hinv u mu]
        congr 1
        exact Finset.prod_congr rfl fun a ha => by rw [localComponent_mul_localEmbedding_of_ne C (hne a ha)])
      hw (Ψ u) (hΨ u mu).1 (hΨ u mu).2
      ((hint ∅ (Finset.empty_subset _)).congr (Eventually.of_forall fun y => by
        simp only [localDomain_empty, Finset.sdiff_empty, Finset.prod_insert hu, Set.indicator_univ]
        ring))
    have B := H' χ ζ (fun y => (CongruenceSetAt u f.n (pv u M.val)).indicator (fun _ => (1 : ℂ)) y * Γ y) w hχ (fun x hx => hζ x (Finset.mem_insert_of_mem hx))
      ((measurable_const.indicator mA).mul hΓ)
      (fun x hx y z => by
        rw [hinv x (Finset.mem_insert_of_mem hx)]
        congr 1
        exact ind_inv C (hne x hx).symm _ y z)
      hw Ψ (fun x hx => hΨ x (Finset.mem_insert_of_mem hx))
      (fun l hl => (hint (insert u l) (Finset.insert_subset_insert u hl)).congr (Eventually.of_forall fun y => by
        simp only [ind_insert, Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hu]
        ring))
    have e1 : ∀ y : G k f.n, (∏ x ∈ insert u V, Ψ x (gv x y).val) * Γ y * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) =
        Ψ u (gv u y).val * ((∏ x ∈ V, Ψ x (gv x y).val) * Γ y) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) := fun y => by
      rw [Finset.prod_insert hu]; ring
    simp only [e1]
    rw [A, ← integral_indicator mA]
    have e2 : (CongruenceSetAt u f.n (pv u M.val)).indicator (fun y : G k f.n => (∏ x ∈ V, Ψ x (gv x y).val) * Γ y * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y)) =
        fun y => (∏ x ∈ V, Ψ x (gv x y).val) * ((CongruenceSetAt u f.n (pv u M.val)).indicator (fun _ => (1 : ℂ)) y * Γ y) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) := by
      funext y
      by_cases h : y ∈ CongruenceSetAt u f.n (pv u M.val) <;> simp [Set.indicator, h]
    rw [e2, B, Finset.prod_insert hu, localDomain_insert, ← setIntegral_indicator mA]
    have e3 : (CongruenceSetAt u f.n (pv u M.val)).indicator (fun y : G k f.n => Γ y * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y)) =
        fun y => (CongruenceSetAt u f.n (pv u M.val)).indicator (fun _ => (1 : ℂ)) y * Γ y * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) := by
      funext y
      by_cases h : y ∈ CongruenceSetAt u f.n (pv u M.val) <;> simp [Set.indicator, h]
    rw [e3, ofReal_mul]
    ring

end GeneralLinearForms.EpsilonFactors₂
