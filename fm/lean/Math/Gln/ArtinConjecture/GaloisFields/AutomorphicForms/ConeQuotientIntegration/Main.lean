import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaSeries
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.FundamentalDomainSlab
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinGalois.Z ArtinGaloisProofs.z6quo
open scoped ComplexOrder Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.z6quo

theorem eqv_of {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} {d : Bool} {n : ℕ} {η : X.ValuedDifferentialForm n}
    (h : X.Closed d η) : X.Eqv d η := ⟨h.smooth, h.eqv, h.lev, h.scale, h.basic⟩

end ArtinGaloisProofs.z6quo

theorem ArtinGalois.Z.quoL_holds : ArtinGalois.Z.QuotientUnfoldingLintegral := by
  unfold ArtinGalois.Z.QuotientUnfoldingLintegral ArtinGalois.Z.ForallSetups
  intro K _ _ N X D hD F hF
  refine (ArtinGaloisProofs.z6quo.lint_sum X hD hF.aemeasurable).trans (lintegral_congr fun z => tsum_congr fun g => ?_)
  simp [cc, T, Rat.cast_abs]

theorem ArtinGalois.Z.quo_holds : ArtinGalois.Z.Quo := by
  unfold ArtinGalois.Z.Quo ArtinGalois.Z.ForallSetupsDomainsForms
  intro K _ _ N X D η' η hD hη' hη
  refine ⟨fun A hA => integrableOn_slab X hD hA (eqv_of hη) ?_, fun A hA => ?_⟩
  · obtain ⟨C, A₀, hC, hC0, hw⟩ := hη.cpt
    refine ⟨C, A₀, hC, hC0, fun x hx a h => ?_⟩
    obtain ⟨g, r, hr, x₀, hx₀, a₀, ha₀, u, hu, e1, e2⟩ := hw x hx (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out fun h0 => h (by
      simp [G, Setup.top, h0])
    refine ⟨g, r, hr, x₀, hx₀, a₀, ha₀, e1, ?_⟩
    rw [← QuotientGroup.out_eq' (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U), e2, QuotientGroup.mk_mul_of_mem _ hu]
    rfl
  have hint : ∀ D', X.IsStrictFundamentalDomain D' → IntegrableOn (G X η' A) (X.slab D') X.μ := fun D' hD' => by
    refine integrableOn_slab X hD' (eqv_of hη') hA ?_
    obtain ⟨C, A₀, hC, hC0, hw⟩ := hη'.cpt
    refine ⟨C, A₀, hC, hC0, fun x hx a h => ?_⟩
    obtain ⟨g, r, hr, x₀, hx₀, a₀, ha₀, u, hu, e1, e2⟩ := hw x hx (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out fun h0 => h (by
      simp [G, Setup.top, h0])
    refine ⟨g, r, hr, x₀, hx₀, a₀, ha₀, e1, ?_⟩
    rw [← QuotientGroup.out_eq' (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U), e2, QuotientGroup.mk_mul_of_mem _ hu]
    rfl
  refine ⟨hint D hD, fun D' hD' => ?_, fun F hF hi => ?_⟩
  · let S : Set X.Z := {z | 1 ≤ X.m z ∧ X.m z ≤ Real.exp 1}
    have hS : MeasurableSet S :=
      (measurableSet_le measurable_const (m_meas X)).inter (measurableSet_le (m_meas X) measurable_const)
    have hf : ∀ D', X.IsStrictFundamentalDomain D' → IntegrableOn (S.indicator (G X η' A)) D' X.μ := fun D' hD' => by
      rw [IntegrableOn, integrable_indicator_iff hS, IntegrableOn, Measure.restrict_restrict hS, Set.inter_comm]
      exact hint D' hD'
    have he : ∀ D', X.pair D' η' A = ∫ z in D', S.indicator (G X η' A) z ∂X.μ := fun D' => by
      rw [setIntegral_indicator hS]; rfl
    rw [he, he]
    refine indep X hD hD' (hf D hD) (hf D' hD') fun g z hz => ?_
    by_cases h : z ∈ S
    · have h' : T X g z ∈ S := by show _ ∧ _; rw [m_T]; exact h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
      exact G_T X (eqv_of hη') hA g hz
    · have h' : T X g z ∉ S := by show ¬(_ ∧ _); rw [m_T]; exact h
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h', mul_zero]
  · rw [int_fd X hD hi fun z hz => Set.indicator_of_notMem (s := X.cone) hz _]
    refine setIntegral_congr_fun hD.1 fun z hz => tsum_congr fun g => ?_
    obtain ⟨u, hu, e⟩ := out_smul X (iK K N g) z.2
    rw [show (T X g z).2 = iK K N g • z.2 from rfl, e, show (T X g z).1 = X.act g z.1 from rfl,
      Set.indicator_of_mem (act_cone X g (hD.2.1 z hz)), hF _ u hu]
    congr 1
    show ((cc g : ℝ) : ℂ) = _
    have hq : ((Algebra.norm ℚ g.val.det : ℚ) ^ 2 : ℂ) = ((((|Algebra.norm ℚ g.val.det| : ℚ) : ℝ) ^ 2 : ℝ) : ℂ) := by
      rw [Rat.cast_abs, sq_abs]; push_cast; rfl
    rw [hq, show ((N : ℂ) / 2) = (((N : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow (sq_nonneg _),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (Rat.cast_nonneg.2 (abs_nonneg _)),
      show ((2 : ℕ) : ℝ) * ((N : ℝ) / 2) = (N : ℝ) by push_cast; ring, Real.rpow_natCast]
    rfl
