import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalIntegrals.InnerIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntegralOneSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem det_cont : Continuous fun g : G k n => GeneralLinearGroup.det g := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact Units.continuous_val.matrix_det
  · have : (fun g : G k n => ((GeneralLinearGroup.det g)⁻¹ : (Ad k)ˣ).val) = fun g => (g⁻¹).val.det := by
      funext g; rw [← map_inv]; rfl
    show Continuous fun g : G k n => ((GeneralLinearGroup.det g)⁻¹ : (Ad k)ˣ).val
    rw [this]
    exact (Units.continuous_val.comp continuous_inv).matrix_det

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.AllIdeleLogNormProperties → HaarSplitsAtOnePlace → TruncatedOperatorFiniteSum → IntegralOperatorLevel → LevelIffLocalLevel → St_cau → St_pi → St_schur → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → ModulusWithGivenComponent → St_ser → St_side := by
  intro hb hl hon hfs hio hlev hcau hpi hsch hc _ _ _ _ _ _ _ hser k _ _ _ _ v μ _ f φ M hφ hM hS
  have Bs := hb k
  have C := hc k f.n
  have ht0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  obtain ⟨ω, hω, hA⟩ := hcau k f φ {v} hφ
  have Aφ := hA φ (self_mem_span_translates C φ)
  have PI := hpi k f.n ω φ φ φ f.pos hω Aφ Aφ Aφ
  obtain ⟨cf, -⟩ := id hφ
  have hP : TranslatedInnerProduct φ φ 1 ≠ 0 := fun e => cf.ne (PI.2.2.2.2.1 e)
  obtain ⟨c₁, hc₁, hone⟩ := hon k v f.n μ (pv v M.val) ht0 hM.le
  refine ⟨c₁ / TranslatedInnerProduct φ φ 1, div_ne_zero (ofReal_ne_zero.2 hc₁.ne') hP, fun χ ζ Γ w hχ hζ hΓm hΓ hw Ψ hΨ hBi hInt => ?_⟩
  have Lφ := (hlev k v f.n M φ).1 hS.1
  have LΦ := Phi_lev Bs Lφ hζ
  obtain ⟨cP, CP, hCP⟩ := PI.1
  have bΦ : ∀ h : G k f.n, ‖TranslatedInnerProduct φ φ h * χ (GeneralLinearGroup.det h)‖ ≤ CP := fun h => by rw [norm_mul, hχ.abs, mul_one]; exact hCP h
  have cΦ : Continuous fun h : G k f.n => TranslatedInnerProduct φ φ h * χ (GeneralLinearGroup.det h) := cP.mul (hχ.cont.comp det_cont)
  have cl : Continuous (lnd : G k f.n → ℝ) := GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.continuous_logDet₃ hl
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
    rw [inner C hc hl μ (fun g : G k f.n => TranslatedInnerProduct φ φ g * χ (GeneralLinearGroup.det g)) Γ hΓ w hBi hy]
    have hre : ((f.n : ℝ) + 1) / 2 ≤ (w - ((f.n : ℂ) - 1) / 2).re := by
      have : (w - ((f.n : ℂ) - 1) / 2).re = w.re - ((f.n : ℝ) - 1) / 2 := by simp
      rw [this]; linarith
    have ser := (hser k v f.n μ _ (finitePlaceEmbedding v) _ (pv v M.val) CP ht0 LΦ bΦ Ψ hΨ).2 (w - ((f.n : ℂ) - 1) / 2) y hre
    rw [← ser.tsum_eq]
    have t1 : ∀ e : ℤ, exp (-(w - ((f.n : ℂ) - 1) / 2 - (f.n + 1) / 2) * e * Real.log (q v)) * LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) (fun g : G k f.n => TranslatedInnerProduct φ φ g * χ (GeneralLinearGroup.det g)) y =
        ζ ^ e * qe v f.n (w - (f.n - 1) / 2) e * tc v μ Ψ φ e * (χ (GeneralLinearGroup.det y) * TranslatedInnerProduct φ φ y / TranslatedInnerProduct φ φ 1) := by
      intro e
      rw [innerIntegral_matrixCoefficient Bs hc hfs hio hlev hpi hsch μ f hφ hM hS ω hω hA hP hζ hΨ hBi e hy]
      unfold qe
      ring
    rw [tsum_congr t1, tsum_mul_right]
    ring
  rw [setIntegral_congr_fun (congruenceAtPlace_measurableSet C _) key, integral_mul_const]
  ring

end GeneralLinearForms.Proofs₂.LocalIntegralOneSide
