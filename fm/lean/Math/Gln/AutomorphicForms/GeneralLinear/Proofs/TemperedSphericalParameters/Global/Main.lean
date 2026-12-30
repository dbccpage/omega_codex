import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedSphericalParameters.Global.MatrixCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalSphericalParametersProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.PoincareParseval GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.SphericalVectors

theorem main : ConverseTheoremPreliminaries.St_base → AdelicAnalysis.CharacterWeakApproximation → ReductionTheory.St_sl → ConverseTheoremPreliminaries.SliceMeasureIntegration → ClassAdmissibility.St_no → DeterminantOperators.TranslateIntegralHasLevel → ClassAdmissibility.ClassRightTranslate → SmoothVectors₃.LevelEigenspaceClosed → ClassAdmissibility.ClassInnerProductProperties → GlobalArchimedeanVectors.ArchimedeanConvolutionPreservesLevel → GlobalArchimedeanVectors.WeakInfinitesimalCharacterTransfer → PoincareParseval.AllPlaceFactorProperties → ArchimedeanBounds.HaarMeasureAndTestFunctionsExist → JacquetFunctionals.St_k2 → SphericalVectors.CompactWeightProperties → ArchimedeanRankinSelberg.ExistsUnitaryProbabilityMeasure → TemperedSphericalParameters.St_loc → TemperedSphericalParameters.TemperedSphericalParametersGlobal := by
  intro b wa sl slz no lvM clX hsp ipT cjC kil hpc hm k2 bk nuk loc k _ _ _ 𝕜 _ P f g v₀ l hP h₀ hK ⟨ψ, hψ, hS, μ, _, _, hμ⟩ hs hI
  have A := hpc k 𝕜 P f.n
  obtain ⟨ν, hν⟩ := (hm 𝕜 f.n).1
  obtain ⟨ρ, hρ⟩ := nuk 𝕜 f.n
  have := hρ.1
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : SecondCountableTopology (Matrix (Fin f.n) (Fin f.n) 𝕜) := inferInstanceAs (SecondCountableTopology (_ → _ → _))
  have : SecondCountableTopology (GL (Fin f.n) 𝕜) := sc_units _
  have := sf hν
  have := (slz k f.n f.pos).1
  obtain ⟨b1, b2, b3, b4⟩ := bk 𝕜 f.n ρ hρ
  have ψW : IsCuspFormOfClass f ψ := ⟨hψ, by
    filter_upwards [hS, show ∀ᶠ v in cofinite, _ from hs] with v h1 ⟨a, h2, _⟩
    exact ⟨a, h2, h1 a h2⟩⟩
  obtain ⟨x, hx⟩ := exists_inner_translate_ne_zero b wa sl slz no lvM clX ψW h₀
  obtain ⟨w, rfl⟩ := exists_boundedContinuous_of_cuspForm hψ
  set y := (P.π x)⁻¹ with hy
  have uC := clX k f v₀ (P.off x) h₀
  obtain ⟨u, hu⟩ := exists_boundedContinuous_of_cuspForm uC.1
  have hβ := UnitaryGroupWeight.integrable_bK_of_NuK ρ hρ
  have hj : Continuous fun o : GL (Fin f.n) 𝕜 => P.j (o * y) := A.cont.1.comp (continuous_mul_const y)
  set θ := cb hβ hj.measurable w with hθ
  have ne : ⇑θ ≠ 0 := fun e => by
    have h1 := ip_cb_left_eq_integral hβ hj.measurable w u
    rw [← hθ, e, integral_congr_ae (g := fun o => bK o * ip w fun g => v₀ (g * x)) (hρ.2.1.mono fun o ho => by
      by_cases e0 : bK o = 0
      · simp only [e0, zero_mul]
      · beta_reduce
        rw [hu, ip_right_translate_eq_of_Wc b wa sl ψW (.of uC)]
        congr 2
        funext g
        have d := (b2 o ho).2 e0
        rw [← map_inv, mul_assoc, ← A.commuteOfProjEqOne _ _ (A.off.2.1 x), _root_.mul_inv_rev, hy, inv_inv, map_mul, ← mul_assoc (P.off x), A.off.2.2.2.2, ← mul_assoc]
        exact hK _ ((k2 𝕜 f.n).2.1 o o ho ho).2.1 (fun h => by rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, d h, Ring.inverse_one]) _), integral_mul_const] at h1
    exact mul_ne_zero b4 hx (h1.symm.trans (by simp [ip]))
  have θW : IsCuspFormOfClass f θ := Wc_cb_of_ne_zero b hsp A hP hβ hj.measurable ψW ne
  have θK : FxK P.j θ := fun κ hκ d g => by
    rw [cb_apply_eq_integral, cb_apply_eq_integral]
    conv_rhs => rw [← (hρ.2.2 κ hκ).1]
    rw [integral_map (f := fun x => bK x * w (g * P.j (x * y))) (continuous_const_mul κ).measurable.aemeasurable (b1.mul (w.continuous.comp (continuous_const.mul hj))).aestronglyMeasurable]
    simp only [(b3 κ _ hκ d).1, map_mul, mul_assoc]
  have θI := weakInduction_of_wc b wa sl slz no lvM clX hsp ipT cjC A hP hν h₀ (fun v hv => (kil k 𝕜 P f ν l hP hν).2.1 g v hs hI hv) θW
  refine loc 𝕜 f.n ν (fun x => mc μ θ (P.j x)) l hν ((mc_cont θW.1).comp A.cont.1) (by simpa only [map_one] using mc_one θW.1) (fun o ho d g => ?_) (fun z => ?_) ⟨θI.1, fun F hF g => ?_⟩ ?_
  · simp only [mc, MonoidHom.id_apply, map_mul, ← mul_assoc, θK o ho d]
  · simp only [map_mul, A.dg.2.1]
    exact (mc_cen θW.1 (P.ι z)).imp fun c hc => ⟨hc.1, fun x => hc.2 _⟩
  · simpa only [AdaptedFunctions.cj, MonoidHom.id_apply, map_mul] using integral_matrixCoefficient_eq_zero (μ := μ) (cci hν hF.1) A.cont.1 θW.1 (θI.2 F hF) (P.j g)
  · have h1 : LpS fun x => mc μ w (P.j x) := hμ
    have h2 := lp_mean k2 bk f.pos (c := fun x => mc μ w (P.j (y⁻¹ * x * y))) ((mc_cont hψ).comp (A.cont.1.comp (by fun_prop))) (fun z x => by
      obtain ⟨c, c1, c2⟩ := mc_cen (μ := μ) hψ (P.ι z)
      rw [← mul_assoc, mul_scalar_comm₃, mul_assoc, mul_assoc, map_mul, A.dg.2.1, c2, norm_mul, c1, one_mul, mul_assoc]) (lp_conj h1 y) hρ
    refine (show LpS fun x => mc μ θ (P.j x) from ?_)
    convert h2 using 2 with x
    rw [hθ, matrixCoefficient_cb_eq_integral hβ hj w hψ]
    simp only [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc]

end GeneralLinearForms.Proofs₂.GlobalSphericalParametersProof
