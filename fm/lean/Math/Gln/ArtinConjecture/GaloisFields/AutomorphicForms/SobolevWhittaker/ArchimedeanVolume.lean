import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.JacobianBound
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
set_option autoImplicit false
open NumberField Matrix MeasureTheory IsDedekindDomain Set
open scoped Classical Matrix.Norms.Operator ENNReal
noncomputable section
namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicAnalyticInputs
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

theorem haar_lint [MeasurableSpace (GL (Fin r) (AutomorphicRepresentationsGL.FiniteAdeles₄ k))] (μ' : Measure (RamanujanSelberg.GK k r))
    (ν : Measure (InfinitePlaceMatrices k r × GL (Fin r) (AutomorphicRepresentationsGL.FiniteAdeles₄ k))) (c : ℝ) (hc : 0 < c)
    (hD : ∀ F : RamanujanSelberg.GK k r → ℂ, (Integrable F μ' ↔ Integrable (fun p => F (RankinSelbergTheory.E5.eX p) * RankinSelbergTheory.E5.dX p) ν) ∧
      ∫ g, F g ∂μ' = c * ∫ p, F (RankinSelbergTheory.E5.eX p) * RankinSelbergTheory.E5.dX p ∂ν)
    (F : RamanujanSelberg.GK k r → ℝ) (hF : Integrable F μ') (h0 : ∀ x, 0 ≤ F x) :
    ∫⁻ x, ENNReal.ofReal (F x) ∂μ' =
      ENNReal.ofReal c * ∫⁻ p, ENNReal.ofReal (F (RankinSelbergTheory.E5.eX p)) * ENNReal.ofReal (RankinSelbergTheory.GodementJacquetTestFunction₂.RR p.1) ∂ν := by
  have h1 := hD (fun x => (F x : ℂ))
  have e1 : (fun p => ((F (RankinSelbergTheory.E5.eX p) : ℂ)) * RankinSelbergTheory.E5.dX p) =
      fun p => ((F (RankinSelbergTheory.E5.eX p) * RankinSelbergTheory.GodementJacquetTestFunction₂.RR p.1 : ℝ) : ℂ) := funext fun p => by
    rw [RankinSelbergTheory.GodementJacquetTestFunction₂.godementJacquet_density_eq_archimedean]; push_cast; ring
  have hI := h1.1.1 hF.ofReal
  rw [e1] at hI
  have hG : Integrable (fun p => F (RankinSelbergTheory.E5.eX p) * RankinSelbergTheory.GodementJacquetTestFunction₂.RR p.1) ν := by
    have := hI.re
    simpa using this
  have e2 := h1.2
  rw [e1, integral_complex_ofReal, integral_complex_ofReal] at e2
  have e3 : ∫ x, F x ∂μ' = c * ∫ p, F (RankinSelbergTheory.E5.eX p) * RankinSelbergTheory.GodementJacquetTestFunction₂.RR p.1 ∂ν := by exact_mod_cast e2
  rw [← ofReal_integral_eq_lintegral_ofReal hF (Filter.Eventually.of_forall h0), e3, ENNReal.ofReal_mul hc.le,
    ofReal_integral_eq_lintegral_ofReal hG
      (Filter.Eventually.of_forall fun p => mul_nonneg (h0 _) (RankinSelbergTheory.GodementJacquetTestFunction₂.RR_nonneg _))]
  congr 1
  exact lintegral_congr fun p => ENNReal.ofReal_mul (h0 _)

end ArtinGaloisProofs.WhittakerSobolevBound

namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicAnalyticInputs
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

theorem eX_exponentialCoordinateMap (δ : ℝ) (t : LieAlgebraBasisIndex k r → ℝ) :
    RankinSelbergTheory.E5.eX ((ExponentialCoordinateMap (δ • t), 1) : InfinitePlaceMatrices k r × GL (Fin r) (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) = eG (P δ t) := by
  rw [eX_P]; exact Prod.ext rfl (oneParameterProduct_finitePart_eq_one δ t).symm

theorem S_cpt' (δ : ℝ) (L : ℕ) (hL : 0 < L) : IsCompact (S (k := k) (r := r) δ L) := by
  rw [S_eq]; exact (isCompact_Icc.prod (KL_cpt L hL)).image (((P_cont δ).comp continuous_fst).mul continuous_snd)

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem arch : ArchimedeanSobolevBound := by
  intro k _ _ _ r Z hr
  have hB : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  have hH := Z.h
  obtain ⟨δ, hδ, K, hK, hvol, hjac⟩ := jac_cube (k := k) (r := r)
  letI mGF : MeasurableSpace (GL (Fin r) (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) := borel _
  have hBF : BorelSpace (GL (Fin r) (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) := ⟨rfl⟩
  have hSC : SecondCountableTopology (GL (Fin r) (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) := inferInstance
  have hσ : SigmaCompactSpace (GL (Fin r) (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) := sigmaCompactSpace_of_locallyCompact_secondCountable
  set μf : Measure (GL (Fin r) (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) := Measure.haar with hμf
  set μ' : Measure (RamanujanSelberg.GK k r) := Z.μ.map eG with hμ'
  have hμ'H : μ'.IsHaarMeasure := eG.isHaarMeasure_map Z.μ
  obtain ⟨c, hc, hD⟩ := RankinSelbergTheory.GodementJacquetTestFunction₂.haarDec k r μ' μf hμ'H inferInstance
  set ν : Measure (InfinitePlaceMatrices k r × GL (Fin r) (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) := (volume : Measure (InfinitePlaceMatrices k r)).prod μf with hν
  have HL := haar_lint μ' ν c hc (fun F => hD F)
  set Pcδ := ExponentialCube (k := k) (r := r) δ with hPcδ
  have hPcc : IsCompact Pcδ := isCompact_Pc δ
  have hPcm : MeasurableSet Pcδ := hPcc.isClosed.measurableSet
  have hPcU : Pcδ ⊆ InvertibleAtComplexPlaces k r := Pc_subset δ
  have hne : Pcδ.Nonempty := ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨m0, hm0, hmin⟩ := hPcc.exists_isMinOn hne (jacobianFactor_continuousOn.mono hPcU)
  set d0 := RankinSelbergTheory.GodementJacquetTestFunction₂.RR (K := k) (n := r) m0 with hyp382
  have hd0 : 0 < d0 := jacobianFactor_pos m0 (hPcU hm0)
  obtain ⟨MA, hMA⟩ := hPcc.exists_bound_of_continuousOn (jacobianFactor_continuousOn.mono hPcU)
  set A := ∫⁻ m in Pcδ, ENNReal.ofReal (RankinSelbergTheory.GodementJacquetTestFunction₂.RR (K := k) (n := r) m) with hAdef
  have hA : A ≠ ⊤ := by
    have h1 : A ≤ ∫⁻ m in Pcδ, ENNReal.ofReal MA :=
      setLIntegral_mono' hPcm fun m hm => ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hMA m hm))
    rw [setLIntegral_const] at h1
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPcc.measure_lt_top.ne) h1
  have hKF : ∀ L : ℕ, 0 < L → MeasurableSet (FiniteCongruencePart (k := k) (r := r) L) := fun L hL =>
    ((KL_cpt L hL).image (continuous_snd.comp eG.continuous)).isClosed.measurableSet
  have hGS : ∀ L : ℕ, 0 < L → IsCompact (eG '' S (k := k) (r := r) δ L) := fun L hL =>
    (S_cpt' δ L hL).image eG.continuous
  have hU : ∀ L : ℕ, 0 < L → Z.μ (S δ L) ≤ ENNReal.ofReal c * A * μf (FiniteCongruencePart L) := by
    intro L hL
    have hGSm : MeasurableSet (eG '' S (k := k) (r := r) δ L) := (hGS L hL).isClosed.measurableSet
    have hF1 : Integrable ((eG '' S (k := k) (r := r) δ L).indicator fun _ => (1 : ℝ)) μ' :=
      (continuous_const.continuousOn.integrableOn_compact (hGS L hL)).integrable_indicator hGSm
    have e1 : Z.μ (S δ L) = μ' (eG '' S (k := k) (r := r) δ L) := by
      rw [hμ', Measure.map_apply (show Measurable (eG : RamanujanSelberg.G k r → RamanujanSelberg.GK k r) from eG.continuous.measurable) hGSm, Set.preimage_image_eq _ eG.injective]
    have e2 : μ' (eG '' S (k := k) (r := r) δ L) =
        ∫⁻ x, ENNReal.ofReal ((eG '' S (k := k) (r := r) δ L).indicator (fun _ => (1 : ℝ)) x) ∂μ' := by
      rw [← lintegral_indicator_one hGSm]
      congr 1; funext x
      by_cases hx : x ∈ eG '' S (k := k) (r := r) δ L <;> simp [hx]
    rw [e1, e2, HL _ hF1 (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x), mul_assoc]
    gcongr
    calc ∫⁻ p, ENNReal.ofReal ((eG '' S (k := k) (r := r) δ L).indicator (fun _ => (1 : ℝ)) (RankinSelbergTheory.E5.eX p)) *
          ENNReal.ofReal (RankinSelbergTheory.GodementJacquetTestFunction₂.RR p.1) ∂ν
        ≤ ∫⁻ p, Pcδ.indicator (fun m => ENNReal.ofReal (RankinSelbergTheory.GodementJacquetTestFunction₂.RR (K := k) (n := r) m)) p.1 *
          (FiniteCongruencePart (k := k) (r := r) L).indicator 1 p.2 ∂ν := by
          refine lintegral_mono fun p => ?_
          obtain ⟨m, y⟩ := p
          by_cases hx : RankinSelbergTheory.E5.eX (m, y) ∈ eG '' S (k := k) (r := r) δ L
          · by_cases hu : m ∈ InvertibleAtComplexPlaces k r
            · obtain ⟨h1, h2⟩ := qb δ L m y hu hx
              rw [Set.indicator_of_mem hx, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
              simp
            · have : ∃ w, (of (m.2 w)).det = 0 := by simpa [InvertibleAtComplexPlaces] using hu
              simp [qc hr m this]
          · simp [hx]
      _ = A * μf (FiniteCongruencePart L) := by
          rw [hν, lintegral_prod_mul (f := Pcδ.indicator (fun m => ENNReal.ofReal (RankinSelbergTheory.GodementJacquetTestFunction₂.RR (K := k) (n := r) m)))
            (g := (FiniteCongruencePart (k := k) (r := r) L).indicator 1)
            (((ENNReal.measurable_ofReal.comp RankinSelbergTheory.GodementJacquetTestFunction₂.measurable_RR).indicator hPcm).aemeasurable)
            ((measurable_one.indicator (hKF L hL)).aemeasurable), lintegral_indicator hPcm,
            lintegral_indicator_one (hKF L hL)]
  have hLw : ∀ L : ℕ, 0 < L → ∀ ψ : RamanujanSelberg.G k r → ℝ, Continuous ψ → (∀ x, 0 ≤ ψ x) →
      (∀ u ∈ LevelCongruenceSet (k := k) (r := r) L, ∀ x, ψ (x * u) = ψ x) →
      ENNReal.ofReal c * (∫⁻ m in Pcδ, ENNReal.ofReal (ψ (eG.symm (RankinSelbergTheory.E5.eX (m, 1))) *
        RankinSelbergTheory.GodementJacquetTestFunction₂.RR (K := k) (n := r) m)) * μf (FiniteCongruencePart L) ≤ ∫⁻ x in S δ L, ENNReal.ofReal (ψ x) ∂Z.μ := by
    intro L hL ψ hψ h0 hinv
    have hGSm : MeasurableSet (eG '' S (k := k) (r := r) δ L) := (hGS L hL).isClosed.measurableSet
    set F2 : RamanujanSelberg.GK k r → ℝ := (eG '' S (k := k) (r := r) δ L).indicator (fun x => ψ (eG.symm x)) with hyp159
    have hF2 : Integrable F2 μ' :=
      ((hψ.comp eG.symm.continuous).continuousOn.integrableOn_compact (hGS L hL)).integrable_indicator hGSm
    have hF20 : ∀ x, 0 ≤ F2 x := fun x => Set.indicator_nonneg (fun x _ => h0 _) x
    have e1 : ∫⁻ x in S δ L, ENNReal.ofReal (ψ x) ∂Z.μ = ∫⁻ x, ENNReal.ofReal (F2 x) ∂μ' := by
      rw [hμ', lintegral_map (f := fun x => ENNReal.ofReal (F2 x)) (ENNReal.measurable_ofReal.comp
        ((hψ.comp eG.symm.continuous).measurable.indicator hGSm)) (show Measurable (eG : RamanujanSelberg.G k r → RamanujanSelberg.GK k r) from eG.continuous.measurable),
        ← lintegral_indicator (S_cpt' δ L hL).isClosed.measurableSet]
      congr 1; funext x
      by_cases hx : x ∈ S (k := k) (r := r) δ L
      · have : eG x ∈ eG '' S (k := k) (r := r) δ L := ⟨x, hx, rfl⟩
        simp [hyp159, hx, this]
      · have : eG x ∉ eG '' S (k := k) (r := r) δ L := fun ⟨y, hy, he⟩ => hx (eG.injective he ▸ hy)
        simp [hyp159, hx, this]
    rw [e1, HL F2 hF2 hF20, mul_assoc]
    gcongr
    have hcont : ContinuousOn (fun m => ENNReal.ofReal (ψ (eG.symm (RankinSelbergTheory.E5.eX ((m, 1) : InfinitePlaceMatrices k r × _))) *
        RankinSelbergTheory.GodementJacquetTestFunction₂.RR (K := k) (n := r) m)) Pcδ :=
      ENNReal.continuous_ofReal.comp_continuousOn
        ((((hψ.comp eG.symm.continuous).comp_continuousOn continuousOn_eX_invertibleAtComplexPlaces).mul jacobianFactor_continuousOn).mono hPcU)
    calc (∫⁻ m in Pcδ, ENNReal.ofReal (ψ (eG.symm (RankinSelbergTheory.E5.eX (m, 1))) * RankinSelbergTheory.GodementJacquetTestFunction₂.RR (K := k) (n := r) m)) *
          μf (FiniteCongruencePart L)
        = ∫⁻ p, Pcδ.indicator (fun m => ENNReal.ofReal (ψ (eG.symm (RankinSelbergTheory.E5.eX (m, 1))) *
            RankinSelbergTheory.GodementJacquetTestFunction₂.RR (K := k) (n := r) m)) p.1 * (FiniteCongruencePart (k := k) (r := r) L).indicator 1 p.2 ∂ν := by
          rw [hν, lintegral_prod_mul (f := Pcδ.indicator (fun m => ENNReal.ofReal (ψ (eG.symm (RankinSelbergTheory.E5.eX (m, 1))) *
              RankinSelbergTheory.GodementJacquetTestFunction₂.RR (K := k) (n := r) m))) (g := (FiniteCongruencePart (k := k) (r := r) L).indicator 1)
            ((aemeasurable_indicator_iff hPcm).2 (hcont.aemeasurable hPcm))
            ((measurable_one.indicator (hKF L hL)).aemeasurable), lintegral_indicator hPcm,
            lintegral_indicator_one (hKF L hL)]
      _ ≤ ∫⁻ p, ENNReal.ofReal (F2 (RankinSelbergTheory.E5.eX p)) * ENNReal.ofReal (RankinSelbergTheory.GodementJacquetTestFunction₂.RR p.1) ∂ν := by
          refine lintegral_mono fun p => ?_
          obtain ⟨m, y⟩ := p
          by_cases h1 : m ∈ Pcδ
          · by_cases h2 : y ∈ FiniteCongruencePart (k := k) (r := r) L
            · have hx := qa δ L m h1 y h2
              simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply, mul_one, hyp159,
                Set.indicator_of_mem hx]
              rw [qd L ψ hinv m y h2, ENNReal.ofReal_mul (h0 _)]
            · simp [h2]
          · simp [h1]
  have hpos : 0 < Z.μ (S (k := k) (r := r) δ 1) := by
    have h1 := hLw 1 one_pos (fun _ => 1) continuous_const (fun _ => zero_le_one) (fun _ _ _ => rfl)
    have e1 : ∫⁻ x in S (k := k) (r := r) δ 1, ENNReal.ofReal ((fun _ => (1 : ℝ)) x) ∂Z.μ = Z.μ (S δ 1) := by
      simp
    rw [e1] at h1
    refine lt_of_lt_of_le ?_ h1
    have hvol1 : volume (Icc (0 : LieAlgebraBasisIndex k r → ℝ) 1) = 1 := by
      rw [Real.volume_Icc_pi]; simp
    have hvP : volume Pcδ ≠ 0 := by
      intro h0; rw [hvol1, h0, mul_zero] at hvol; exact absurd hvol (by norm_num)
    have hI : ENNReal.ofReal d0 * volume Pcδ ≤
        ∫⁻ m in Pcδ, ENNReal.ofReal ((fun _ => (1 : ℝ)) (eG.symm (RankinSelbergTheory.E5.eX (m, 1))) * RankinSelbergTheory.GodementJacquetTestFunction₂.RR (K := k) (n := r) m) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hPcm fun m hm => ENNReal.ofReal_le_ofReal ?_
      simpa using hmin hm
    have hKF1 : 0 < μf (FiniteCongruencePart (k := k) (r := r) 1) := by
      refine lt_of_lt_of_le (LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.measure_pos μf ⟨1, one_mem _⟩) (measure_mono fun y hy => ?_)
      refine ⟨eG.symm ((1, y) : RamanujanSelberg.GK k r), (mem_KL_one _).2 ⟨by simp, by simpa using hy⟩, by simp⟩
    refine ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc).ne' ?_).ne' hKF1.ne'
    exact (lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hd0).ne' hvP) hI).ne'
  refine ⟨δ, hδ, hpos, (K * A * (ENNReal.ofReal d0)⁻¹).toReal, fun L hL ψ hψ h0 hinv g => ?_⟩
  set ψg : RamanujanSelberg.G k r → ℝ := fun x => ψ (g * x) with hψgdef
  have hψg : Continuous ψg := hψ.comp (continuous_const.mul continuous_id)
  have hinvg : ∀ u ∈ LevelCongruenceSet (k := k) (r := r) L, ∀ x, ψg (x * u) = ψg x := fun u hu x => by
    simp only [hψgdef]; rw [← mul_assoc, hinv u hu]
  set Φ : InfinitePlaceMatrices k r → ℝ≥0∞ := (InvertibleAtComplexPlaces k r).piecewise (fun m => ENNReal.ofReal (ψg (eG.symm (RankinSelbergTheory.E5.eX ((m, 1) : InfinitePlaceMatrices k r × _))))) 0
    with hΦdef
  have hΦm : Measurable Φ := ContinuousOn.measurable_piecewise
    (ENNReal.continuous_ofReal.comp_continuousOn ((hψg.comp eG.symm.continuous).comp_continuousOn continuousOn_eX_invertibleAtComplexPlaces))
    continuousOn_const isOpen_invertibleAtComplexPlaces.measurableSet
  have hJ1 : ENNReal.ofReal (J δ lets ψ g) = ∫⁻ t in Icc (0 : LieAlgebraBasisIndex k r → ℝ) 1, Φ (ExponentialCoordinateMap (δ • t)) := by
    rw [J_cube δ ψ hψ h0 g]
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have hmem : ExponentialCoordinateMap (δ • t) ∈ InvertibleAtComplexPlaces k r := Pc_subset δ ⟨t, ht, rfl⟩
    rw [hΦdef, Set.piecewise_eq_of_mem _ _ _ hmem, eX_exponentialCoordinateMap, ContinuousMulEquiv.symm_apply_apply]
  have hJ2 : ENNReal.ofReal (J δ lets ψ g) ≤
      K * ∫⁻ m in Pcδ, ENNReal.ofReal (ψg (eG.symm (RankinSelbergTheory.E5.eX ((m, 1) : InfinitePlaceMatrices k r × _)))) := by
    rw [hJ1]
    refine (hjac Φ hΦm).trans (le_of_eq ?_)
    congr 1
    exact setLIntegral_congr_fun hPcm fun m hm => by rw [hΦdef, Set.piecewise_eq_of_mem _ _ _ (hPcU hm)]
  have hBd : ENNReal.ofReal d0 * ∫⁻ m in Pcδ, ENNReal.ofReal (ψg (eG.symm (RankinSelbergTheory.E5.eX ((m, 1) : InfinitePlaceMatrices k r × _)))) ≤
      ∫⁻ m in Pcδ, ENNReal.ofReal (ψg (eG.symm (RankinSelbergTheory.E5.eX (m, 1))) * RankinSelbergTheory.GodementJacquetTestFunction₂.RR (K := k) (n := r) m) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hPcm fun m hm => ?_
    rw [← ENNReal.ofReal_mul hd0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hmin hm) (h0 _)
  have hLw' := hLw L hL ψg hψg (fun x => h0 _) hinvg
  have hU' := hU L hL
  have hT : ∫⁻ x in S δ L, ENNReal.ofReal (ψg x) ∂Z.μ = ∫⁻ x in (g * ·) '' S δ L, ENNReal.ofReal (ψ x) ∂Z.μ := by
    have hmp : MeasurePreserving (g * ·) Z.μ Z.μ := measurePreserving_mul_left Z.μ g
    rw [← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_mulLeft g) (fun x => ENNReal.ofReal (ψ x))
      ((g * ·) '' S (k := k) (r := r) δ L), Set.preimage_image_eq _ (mul_right_injective g)]
  set I := ∫⁻ m in Pcδ, ENNReal.ofReal (ψg (eG.symm (RankinSelbergTheory.E5.eX ((m, 1) : InfinitePlaceMatrices k r × _)))) with hIdef
  set B' := ∫⁻ m in Pcδ, ENNReal.ofReal (ψg (eG.symm (RankinSelbergTheory.E5.eX (m, 1))) * RankinSelbergTheory.GodementJacquetTestFunction₂.RR (K := k) (n := r) m)
  set dE := ENNReal.ofReal d0 with hdE
  have hdE0 : dE ≠ 0 := (ENNReal.ofReal_pos.2 hd0).ne'
  have hdEt : dE ≠ ⊤ := ENNReal.ofReal_ne_top
  have key : ENNReal.ofReal (J δ lets ψ g) * Z.μ (S δ L) ≤
      (K * A * dE⁻¹) * ∫⁻ x in (g * ·) '' S δ L, ENNReal.ofReal (ψ x) ∂Z.μ := by
    have hinv1 : dE⁻¹ * dE = 1 := ENNReal.inv_mul_cancel hdE0 hdEt
    calc ENNReal.ofReal (J δ lets ψ g) * Z.μ (S δ L)
        ≤ (K * I) * (ENNReal.ofReal c * A * μf (FiniteCongruencePart L)) := mul_le_mul' hJ2 hU'
      _ = (K * A * dE⁻¹) * (ENNReal.ofReal c * (dE * I) * μf (FiniteCongruencePart L)) := by
          calc (K * I) * (ENNReal.ofReal c * A * μf (FiniteCongruencePart L))
              = (K * A * (dE⁻¹ * dE)) * (ENNReal.ofReal c * I * μf (FiniteCongruencePart L)) := by rw [hinv1]; ring
            _ = _ := by ring
      _ ≤ (K * A * dE⁻¹) * (ENNReal.ofReal c * B' * μf (FiniteCongruencePart L)) := by gcongr
      _ ≤ (K * A * dE⁻¹) * ∫⁻ x in S δ L, ENNReal.ofReal (ψg x) ∂Z.μ := by gcongr
      _ = _ := by rw [hT]
  have hCt : K * A * dE⁻¹ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hK hA) (ENNReal.inv_ne_top.2 hdE0)
  have hSf : Z.μ (S δ L) ≠ ⊤ := (S_cpt' δ L hL).measure_lt_top.ne
  have hgS : IsCompact ((g * ·) '' S (k := k) (r := r) δ L) := (S_cpt' δ L hL).image (continuous_const.mul continuous_id)
  have hint := ofReal_integral_eq_lintegral_ofReal (hψ.continuousOn.integrableOn_compact (μ := Z.μ) hgS)
    (Filter.Eventually.of_forall fun x => h0 x)
  rw [← hint] at key
  have hJ0 : 0 ≤ J δ lets ψ g := J_nonneg δ lets ψ h0 g
  have hI0 : 0 ≤ ∫ x in (g * ·) '' S δ L, ψ x ∂Z.μ := integral_nonneg fun x => h0 x
  rw [← ENNReal.ofReal_toReal hSf, ← ENNReal.ofReal_mul hJ0, ← ENNReal.ofReal_toReal hCt,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at key
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hI0)).1 key

end ArtinGaloisProofs.WhittakerSobolevBound
