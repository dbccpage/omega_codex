import Gln.AutomorphicForms.GeneralLinear.PoincareParseval.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareQuotientMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.PoincareParseval

open scoped Pointwise

theorem main : AdelicAnalysis.St_psi → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef4 → ReductionTheory.St_right → ReductionTheory.St_mod → PoincareParseval.AllPlaceFactorProperties → PoincareParseval.St_cof → PoincareParseval.UnipotentQuotientFiniteMeasure → PoincareParseval.AdaptedMeasureIsQuotientMeasure := by
  intro hψ hM hq hr hmod hP hc hn k _ _ _ 𝕜 _ P m D b hI hb h1
  have A := hP k 𝕜 P m
  have M := hM (Ad k) m
  have : BorelSpace (GL (Fin m) 𝕜) := ⟨rfl⟩
  have := (hq k m 0).2.1
  have um : ∀ y y' : G k m, Uni y → Uni y' → Uni (y * y') := fun y y' h h' => (M.z0 _).1.2 ((M.qs 0).2.1 _ _ ((M.z0 _).1.1 h) ((M.z0 _).1.1 h'))
  have cb : Continuous fun h : G k m => b (P.off h) := hb.cont.comp A.cont.2.2
  have mβ : Measurable fun h : G k m => ‖b (P.off h)‖ₑ ^ 2 := cb.measurable.enorm.pow_const 2
  have mπ : Measurable (P.π (n := m)) := A.cont.2.1.measurable
  have nb : ∀ y g : G k m, Uni y → ‖b (y * g)‖ₑ = ‖b g‖ₑ := fun y g hy => by
    rw [hb.ne y g hy, enorm_mul, ← ofReal_norm (psi _), (hψ k).2.1, ENNReal.ofReal_one, one_mul]
  have nβ : ∀ y g : G k m, Uni y → ‖b (P.off (y * g))‖ₑ = ‖b (P.off g)‖ₑ := fun y g hy => by
    rw [A.off.1, nb _ _ (A.uni.2 y hy).2.1]
  have li : ∀ F : GL (Fin m) 𝕜 → ℝ≥0∞, Measurable F → ∫⁻ g, F g ∂P.lam b = ∫⁻ h, ‖b (P.off h)‖ₑ ^ 2 * F (P.π h) ∂qm k m 0 := fun F hF => by
    rw [AdelicFactorPlace.lam, lintegral_map hF mπ]; exact lintegral_withDensity_eq_lintegral_mul _ mβ (hF.comp mπ)
  have iv : ∀ F : GL (Fin m) 𝕜 → ℝ≥0∞, IsLeftUnipotentInvariant F → ∀ y h : G k m, Uni y → ‖b (P.off (y * h))‖ₑ ^ 2 * F (P.π (y * h)) = ‖b (P.off h)‖ₑ ^ 2 * F (P.π h) := fun F hF y h hy => by
    rw [nβ y h hy, map_mul, hF _ _ (A.uni.2 y hy).1]
  have ur : ∀ γ : GL (Fin m) k, IsUnipotentFromRow 0 γ → Uni (rat γ : G k m) := fun γ h => (M.z0 _).1.2 ((((hM k m).map _ (algebraMap k (Ad k))).2.2.2 γ).2.2.1 0 h)
  refine ⟨by unfold AdelicFactorPlace.lam; infer_instance, fun F hF hN x => ?_, fun F hF hN t => ?_, fun Ω hΩ => ?_, fun h0 => ?_⟩
  · rw [li (fun g => F (g * x)) (hF.comp (continuous_mul_const x).measurable), li _ hF, ← (hr k m 0 (fun h => ‖b (P.off h)‖ₑ ^ 2 * F (P.π h)) (mβ.mul (hF.comp mπ)) fun γ g h => iv F hN _ g (ur γ h)).1 (P.j x)]
    refine lintegral_congr fun h => ?_
    simp only [A.off.1, A.off.2.2.1, mul_one, map_mul, A.pj, Function.comp]
  · have e := (hmod k m).1 (fun h => ‖b (P.off h)‖ₑ ^ 2 * F (P.π h)) (fun i => P.ι (t i)) (mβ.mul (hF.comp mπ)) fun y g h => iv F hN y g ((M.z0 _).2.1.2 h)
    rw [li (fun g => F (dg t * g)) (hF.comp (continuous_const_mul _).measurable), li _ hF]
    simp only [← A.dg.1, A.off.1, A.off.2.2.1, one_mul, map_mul, A.pj, Function.comp] at e
    refine e.trans ?_
    congr 2
    rw [Real.exp_sum, dh, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hI.ln, ArchimedeanWhittaker.md, Real.log_pow, Real.rpow_def_of_pos (norm_pos_iff.2 (t i).ne_zero), ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  · obtain ⟨Ωb, hΩb, hcn⟩ := hb.cn
    obtain ⟨C, hC⟩ := hΩb.exists_bound_of_continuousOn hb.cont.continuousOn
    have k1 : IsCompact (P.off '' Ωb * P.j '' Ω) := (hΩb.image A.cont.2.2).mul (hΩ.image A.cont.1)
    have m1 := ((hc 𝕜 m).2.2.1 Ω hΩ).measurableSet
    have m2 := ((hc (Ad k) m).2.2.1 _ k1).measurableSet
    rw [← lintegral_indicator_one m1, li _ (measurable_one.indicator m1)]
    refine lt_of_le_of_lt (lintegral_mono (g := (UnipotentSaturation₂ (P.off '' Ωb * P.j '' Ω)).indicator fun _ => ENNReal.ofReal C ^ 2) fun g => ?_) ?_
    · by_cases h2 : P.π g ∈ UnipotentSaturation₂ Ω
      swap; · simp [h2]
      by_cases h3 : b (P.off g) = 0
      · simp [h3]
      obtain ⟨y, hy, e⟩ := hcn _ h3
      obtain ⟨y', hy', e'⟩ := id h2
      have : g ∈ UnipotentSaturation₂ (P.off '' Ωb * P.j '' Ω) := by
        refine ⟨P.off y * P.j y', um _ _ (A.uni.2 y hy).2.1 (A.uni.1 y' hy').1, _, ⟨_, e, rfl⟩, _, ⟨_, e', rfl⟩, ?_⟩
        show _ * _ = _
        rw [A.off.1, A.off.2.2.2.1 _ (A.off.2.1 g), map_mul, mul_assoc, ← mul_assoc (P.off g), A.commuteOfProjEqOne _ _ (A.off.2.1 g), mul_assoc, A.off.2.2.2.2, mul_assoc]
      simp only [Set.indicator_of_mem h2, Set.indicator_of_mem this, Pi.one_apply, mul_one]
      rw [← nb y _ hy, ← ofReal_norm]
      gcongr
      exact hC _ e
    · rw [lintegral_indicator_const m2]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (hn k m _ k1).1
  · have e := li (fun _ => 1) measurable_const
    rw [h0, lintegral_zero_measure] at e
    simp only [mul_one] at e
    have e2 := (lintegral_eq_zero_iff mβ).1 e.symm
    have e3 : ∫⁻ g : G k m, ‖b (P.off g)‖ₑ ^ 2 ∂Measure.haar = 0 := by
      rw [(hq k m 0).2.2.1 _ mβ, ← lintegral_zero (μ := qm k m 0)]
      refine lintegral_congr_ae ?_
      filter_upwards [e2] with g hg
      refine ENNReal.tsum_eq_zero.2 fun γ => ?_
      rw [nβ _ _ (ur _ γ.2)]; exact hg
    have e4 : (fun h : G k m => b (P.off h)) =ᵐ[Measure.haar] fun _ => 0 := by
      filter_upwards [(lintegral_eq_zero_iff mβ).1 e3] with g hg
      simpa using hg
    have := congrFun ((cb.ae_eq_iff_eq Measure.haar continuous_const).1 e4) 1
    rw [A.off.2.2.2.1 1 (map_one _)] at this
    exact h1 this

end GeneralLinearForms.Proofs₂.PoincareQuotientMeasure
