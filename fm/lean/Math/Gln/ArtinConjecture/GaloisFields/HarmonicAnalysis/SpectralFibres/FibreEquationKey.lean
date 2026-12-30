import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralFibres.FibreEquationLemmasKey
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField MeasureTheory Filter Topology Set Complex
open scoped Classical Pointwise ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.SmoothingAdjointKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kx ArtinGalois.AutomorphicHeckeAnalysis.Kf ArtinGalois.AutomorphicHeckeAnalysis.FibreFamily ArtinGalois.AutomorphicHeckeAnalysis.Kd

theorem kfEq : KfEq := by
  unfold KfEq
  intro hSp2 hKer hAp hUn k _ _ _ r Z hr Sg n m β hmβ Φ Rop hC hW ev hev u ν U hR E hF
  haveI := Z.h
  haveI := ArtinGaloisProofs.a12_unimod.lcG (k := k) (r := r)
  haveI := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := r)
  haveI : SigmaFinite Z.μ := inferInstance
  haveI : IsFiniteMeasure ν := hR.1
  have hT := fun j => testFunction_adjoint Sg (β j) (hmβ j).2
  have hβc : ∀ i, Continuous (β i) := fun i => ((hmβ i).2.1 []).1
  have hβs : ∀ i, HasCompactSupport (β i) := fun i => (hmβ i).2.2.2.1
  have hβc' : ∀ j, Continuous (fun g => star (β j g⁻¹)) := fun j => ((hT j).1 []).1
  have hβs' : ∀ j, HasCompactSupport (fun g => star (β j g⁻¹)) := fun j => (hT j).2.2.1
  have hBMs : ∀ j, IsBoundedMeasurable₃ (fun y : Dat k × ℂ => star (m j y.1)) := fun j => by
    obtain ⟨hmj, Bj, hBj⟩ := (hmβ j).1
    exact ⟨continuous_star.measurable.comp (hmj.comp measurable_fst), Bj, fun x => by
      rw [norm_star]; exact hBj x.1⟩
  have hBMm : ∀ i, IsBoundedMeasurable₃ (fun y : Dat k × ℂ => m i y.1) := fun i => by
    obtain ⟨hmj, Bj, hBj⟩ := (hmβ i).1
    exact ⟨hmj.comp measurable_fst, Bj, fun x => hBj x.1⟩
  have hlocE := loc_E Z Sg _ ev hev ν U E hF
  set Nt : Dat k × ℂ → RamanujanSelberg.G k r → ℂ := fun p x => ∑ i, m i p.1 * Z.R (β i) (E p) x with hNt
  have hRi := fun i => loc_R Z ν E hF.1 hlocE (β i) (hβc i) (hβs i)
  have hNm : Measurable (Function.uncurry Nt) := by
    have : Function.uncurry Nt = fun q => ∑ i, m i q.1.1 * Function.uncurry (fun p x => Z.R (β i) (E p) x) q := rfl
    rw [this]
    exact Finset.measurable_sum _ fun i _ => ((hmβ i).1.1.comp (measurable_fst.comp measurable_fst)).mul (hRi i).1
  have hlocN : ∀ K : Set (RamanujanSelberg.G k r), IsCompact K → ∫⁻ x in K, ∫⁻ p, ‖Nt p x‖ₑ ∂ν ∂Z.μ < ∞ := by
    intro K hK
    choose Bm hBm using fun i => (hmβ i).1.2
    have hb : ∀ p x, ‖Nt p x‖ₑ ≤ ∑ i, ENNReal.ofReal (Bm i) * ‖Z.R (β i) (E p) x‖ₑ := by
      intro p x
      refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [enorm_mul, ← ofReal_norm_eq_enorm (m i p.1)]
      gcongr; exact hBm i p.1
    have hmi : ∀ i, Measurable fun q : (Dat k × ℂ) × RamanujanSelberg.G k r => ‖Z.R (β i) (E q.1) q.2‖ₑ :=
      fun i => (hRi i).1.enorm
    have e1 : ∀ x, ∫⁻ p, ∑ i, ENNReal.ofReal (Bm i) * ‖Z.R (β i) (E p) x‖ₑ ∂ν =
        ∑ i, ENNReal.ofReal (Bm i) * ∫⁻ p, ‖Z.R (β i) (E p) x‖ₑ ∂ν := fun x => by
      rw [lintegral_finset_sum' (f := fun i p => ENNReal.ofReal (Bm i) * ‖Z.R (β i) (E p) x‖ₑ) _ fun i _ =>
        (measurable_const.mul ((hmi i).comp (measurable_id.prodMk measurable_const))).aemeasurable]
      exact Finset.sum_congr rfl fun i _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    calc ∫⁻ x in K, ∫⁻ p, ‖Nt p x‖ₑ ∂ν ∂Z.μ
        ≤ ∫⁻ x in K, ∫⁻ p, ∑ i, ENNReal.ofReal (Bm i) * ‖Z.R (β i) (E p) x‖ₑ ∂ν ∂Z.μ :=
          lintegral_mono fun x => lintegral_mono fun p => hb p x
      _ = ∫⁻ x in K, ∑ i, ENNReal.ofReal (Bm i) * ∫⁻ p, ‖Z.R (β i) (E p) x‖ₑ ∂ν ∂Z.μ :=
          lintegral_congr fun x => e1 x
      _ = ∑ i, ENNReal.ofReal (Bm i) * ∫⁻ x in K, ∫⁻ p, ‖Z.R (β i) (E p) x‖ₑ ∂ν ∂Z.μ := by
          rw [lintegral_finset_sum' (f := fun i x => ENNReal.ofReal (Bm i) * ∫⁻ p, ‖Z.R (β i) (E p) x‖ₑ ∂ν) _
            fun i _ => (measurable_const.mul (hmi i).lintegral_prod_left').aemeasurable]
          exact Finset.sum_congr rfl fun i _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.sum_lt_top.2 fun i _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hRi i).2 K hK)
  have hrep : ∀ ψ, IsBoundedMeasurable₃ ψ → ∀ᵐ x ∂Z.μ, ∫ p, ψ p * E p x ∂ν = ev x (U (SquareIntegrableClass ν ψ)) := by
    intro ψ hψ
    have hψm : MemLp ψ 2 ν :=
      MemLp.of_bound hψ.1.aestronglyMeasurable hψ.2.choose (Filter.Eventually.of_forall hψ.2.choose_spec)
    filter_upwards [hF.2.2.1] with x hx
    rw [SquareIntegrableClass, dif_pos hψm, ← hx]
    refine integral_congr_ae ?_
    filter_upwards [hψm.coeFn_toLp] with p hp
    rw [hp, mul_comm]
  have hBMs' : ∀ j, IsBoundedMeasurable₃ (star (m j)) := fun j => by
    obtain ⟨hmj, Bj, hBj⟩ := (hmβ j).1
    exact ⟨continuous_star.measurable.comp hmj, Bj, fun x => by
      show ‖star (m j x)‖ ≤ Bj; rw [norm_star]; exact hBj x⟩
  have hBM1 : IsBoundedMeasurable₃ (1 : Dat k × ℂ → ℂ) := ⟨measurable_const, 1, fun _ => by simp⟩
  have st1 : ∀ ψ, IsBoundedMeasurable₃ ψ → ∀ x, ∫ p, ψ p * Nt p x ∂ν =
      ∑ i, Z.R (β i) (fun x' => ev x' (U (SquareIntegrableClass ν (fun y => m i y.1 * ψ y)))) x := by
    intro ψ hψ x
    have hsplit : (fun p => ψ p * Nt p x) = fun p => ∑ i, (m i p.1 * ψ p) * Z.R (β i) (E p) x := by
      funext p; simp only [hNt, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have hfi := fun i => fubini_integral_smoothing_comm Z ν E hF.1 hlocE (β i) (hβc i) (hβs i) _ (BM_mul_of_BM (hBMm i) hψ) x
    rw [hsplit, integral_finset_sum _ fun i _ => (hfi i).1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hfi i).2]
    exact R_congr_ae Z (hrep _ (BM_mul_of_BM (hBMm i) hψ)) (β i) x
  have hKN : ∀ p g, AdjointMulConvolutionSum Z m β p.1 (E p) g = ∑ j, star (m j p.1) * Z.R (fun g => star (β j g⁻¹)) (Nt p) g := by
    intro p g
    have e : (∑ i, m i p.1 • Z.R (β i) (E p)) = Nt p := by
      funext x; simp [hNt, Finset.sum_apply]
    unfold AdjointMulConvolutionSum
    rw [e, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
  have st2 : ∀ φ, IsBoundedMeasurable₃ φ → ∀ g, Integrable (fun p => φ p * AdjointMulConvolutionSum Z m β p.1 (E p) g) ν ∧
      ∫ p, φ p * AdjointMulConvolutionSum Z m β p.1 (E p) g ∂ν = ∑ j, Z.R (fun g => star (β j g⁻¹)) (fun x => ∑ i, Z.R (β i)
        (fun x' => ev x' (U (SquareIntegrableClass ν (fun y => m i y.1 * (φ y * star (m j y.1)))))) x) g := by
    intro φ hφ g
    have hsplit : (fun p => φ p * AdjointMulConvolutionSum Z m β p.1 (E p) g) =
        fun p => ∑ j, (φ p * star (m j p.1)) * Z.R (fun g => star (β j g⁻¹)) (Nt p) g := by
      funext p; rw [hKN, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have hfj := fun j => fubini_integral_smoothing_comm Z ν Nt hNm hlocN _ (hβc' j) (hβs' j) _ (BM_mul_of_BM hφ (hBMs j)) g
    rw [hsplit]
    refine ⟨integrable_finset_sum _ fun j _ => (hfj j).1, ?_⟩
    rw [integral_finset_sum _ fun j _ => (hfj j).1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hfj j).2]
    congr 1
    funext x
    exact st1 _ (BM_mul_of_BM hφ (hBMs j)) x
  have e2 : ∀ φ, IsBoundedMeasurable₃ φ → ∀ g, ∑ j, Z.R (fun g => star (β j g⁻¹)) (fun x => ∑ i, Z.R (β i)
        (fun x' => ev x' (U (SquareIntegrableClass ν (fun y => m i y.1 * (φ y * star (m j y.1)))))) x) g =
      ev g (U (SquareIntegrableClass ν (fun y => y.2 * φ y))) := by
    intro φ hφ
    set ψ : Fin n → Fin n → (Dat k × ℂ → ℂ) := fun i j y => m i y.1 * (φ y * star (m j y.1)) with hψ
    have hF1 : ∀ i j, ∃ h : Z.L2 Sg (fun x' => ev x' (U (SquareIntegrableClass ν (ψ i j)))),
        h.2.2.2.toLp (fun x' => ev x' (U (SquareIntegrableClass ν (ψ i j)))) = KdT Z Φ Rop m β (U (SquareIntegrableClass ν (ψ i j)))  :=
      fun i j => hev.2.2 _ (hR.2.2.1 _)
    choose hL1 hL1e using hF1
    have hF2 : ∀ i j, ∃ h : Z.L2 Sg (Z.R (β i) (fun x' => ev x' (U (SquareIntegrableClass ν (ψ i j))))),
        h.2.2.2.toLp (Z.R (β i) (fun x' => ev x' (U (SquareIntegrableClass ν (ψ i j))))) =
          Rop (β i) (KdT Z Φ Rop m β (U (SquareIntegrableClass ν (ψ i j)))) := fun i j => by
      have hv := (hAp k r Z hr Sg _ (hL1 i j)).1 (β i) (hmβ i).2
      refine ⟨hv, ?_⟩
      rw [← hL1e i j, hC.2.2.2.1 (β i) _ (hL1 i j) hv.2.2.2 (hmβ i).2]
    choose hL2 hL2e using hF2
    have hF3 : ∀ j, ∃ h : Z.L2 Sg (fun x => ∑ i, Z.R (β i) (fun x' => ev x' (U (SquareIntegrableClass ν (ψ i j)))) x),
        h.2.2.2.toLp (fun x => ∑ i, Z.R (β i) (fun x' => ev x' (U (SquareIntegrableClass ν (ψ i j)))) x) =
          ∑ i, Rop (β i) (KdT Z Φ Rop m β (U (SquareIntegrableClass ν (ψ i j)))) := fun j => by
      obtain ⟨h, he⟩ := L2_sum Z Sg (fun i => Z.R (β i) (fun x' => ev x' (U (SquareIntegrableClass ν (ψ i j))))) (fun i => hL2 i j)
      exact ⟨h, he.trans (Finset.sum_congr rfl fun i _ => hL2e i j)⟩
    choose hL3 hL3e using hF3
    have hF4 : ∀ j, ∃ h : Z.L2 Sg (Z.R (fun g => star (β j g⁻¹))
          (fun x => ∑ i, Z.R (β i) (fun x' => ev x' (U (SquareIntegrableClass ν (ψ i j)))) x)),
        h.2.2.2.toLp (Z.R (fun g => star (β j g⁻¹))
          (fun x => ∑ i, Z.R (β i) (fun x' => ev x' (U (SquareIntegrableClass ν (ψ i j)))) x)) =
          Rop (fun g => star (β j g⁻¹)) (∑ i, Rop (β i) (KdT Z Φ Rop m β (U (SquareIntegrableClass ν (ψ i j))))) := fun j => by
      have hv := (hAp k r Z hr Sg _ (hL3 j)).1 _ (hT j)
      refine ⟨hv, ?_⟩
      rw [← hL3e j, hC.2.2.2.1 _ _ (hL3 j) hv.2.2.2 (hT j)]
    choose hL4 hL4e using hF4
    obtain ⟨hL5, hL5e⟩ := L2_sum Z Sg (fun j => Z.R (fun g => star (β j g⁻¹))
          (fun x => ∑ i, Z.R (β i) (fun x' => ev x' (U (SquareIntegrableClass ν (ψ i j)))) x)) hL4
    have hUψ : ∀ i j, U (SquareIntegrableClass ν (ψ i j)) = Φ (m i) (Φ (star (m j)) (U (SquareIntegrableClass ν φ))) := by
      intro i j
      have h := hR.2.2.2.2.1 (fun x => m i x * star (m j x)) φ (BM_mul_of_BM (hmβ i).1 (hBMs' j)) hφ
      have e : ψ i j = fun y => (fun x => m i x * star (m j x)) y.1 * φ y := by
        funext y; simp only [hψ]; ring
      rw [e, h, show (fun x => m i x * star (m j x)) = m i * star (m j) from rfl,
        hC.1 _ _ (hmβ i).1 (hBMs' j)]
      rfl
    have hcl : ∑ j, Rop (fun g => star (β j g⁻¹)) (∑ i, Rop (β i) (KdT Z Φ Rop m β (U (SquareIntegrableClass ν (ψ i j))))) =
        KdT Z Φ Rop m β (U (SquareIntegrableClass ν (fun y => y.2 * φ y))) := by
      simp_rw [hUψ]
      rw [class_alg Z Sg m β hmβ Φ Rop hC (U (SquareIntegrableClass ν φ)), ← hR.2.2.2.2.2.1 φ hφ]
    obtain ⟨hL6, hL6e⟩ := hev.2.2 _ (hR.2.2.1 (SquareIntegrableClass ν (fun y => y.2 * φ y)))
    have hae : (fun g => ∑ j, Z.R (fun g => star (β j g⁻¹))
          (fun x => ∑ i, Z.R (β i) (fun x' => ev x' (U (SquareIntegrableClass ν (ψ i j)))) x) g) =ᵐ[Z.μ.restrict Z.D]
        fun g => ev g (U (SquareIntegrableClass ν (fun y => y.2 * φ y))) := by
      rw [← MemLp.toLp_eq_toLp_iff hL5.2.2.2 hL6.2.2.2, hL5e, hL6e, Finset.sum_congr rfl fun j _ => hL4e j, hcl]
    intro g
    exact congrFun (cont_eq Z hL5.1 hL6.1 hL5.2.1 hL6.2.1 hae) g
  have e3 : ∀ φ, IsBoundedMeasurable₃ φ → ∀ᵐ g ∂Z.μ, Integrable (fun p => φ p * (p.2 * E p g)) ν ∧
      ∫ p, φ p * (p.2 * E p g) ∂ν = ev g (U (SquareIntegrableClass ν (fun y => y.2 * φ y))) := by
    intro φ hφ
    obtain ⟨Bφ, hBφ⟩ := hφ.2
    have hbd : ∀ᵐ y ∂ν, ‖y.2 * φ y‖ ≤ ‖KdT Z Φ Rop m β‖ * Bφ := by
      filter_upwards [hR.2.2.2.1] with y hy
      rw [norm_mul]; exact mul_le_mul hy.2 (hBφ y) (norm_nonneg _) (norm_nonneg _)
    have hτm : MemLp (fun y : Dat k × ℂ => y.2 * φ y) 2 ν :=
      MemLp.of_bound (measurable_snd.mul hφ.1).aestronglyMeasurable _ hbd
    filter_upwards [hF.2.2.1, hF.2.1] with g hg hm
    refine ⟨?_, ?_⟩
    · have hi : Integrable (fun p => (p.2 * φ p) * E p g) ν :=
        Integrable.bdd_mul (hm.integrable (by norm_num)) (measurable_snd.mul hφ.1).aestronglyMeasurable hbd
      exact hi.congr (Filter.Eventually.of_forall fun p => by simp only; ring)
    · rw [SquareIntegrableClass, dif_pos hτm, ← hg]
      refine integral_congr_ae ?_
      filter_upwards [hτm.coeFn_toLp] with p hp
      rw [hp]; ring
  obtain ⟨P, hPm, hPdet⟩ := det_family (Dat k × ℂ)
  have hind : ∀ s, IsBoundedMeasurable₃ ((P s).indicator (fun _ => (1 : ℂ))) := fun s =>
    ⟨measurable_const.indicator (hPm s), 1, fun p => by
      by_cases hp : p ∈ P s <;> simp [hp]⟩
  have h5 : ∀ᵐ g ∂Z.μ, ∀ᵐ p ∂ν, AdjointMulConvolutionSum Z m β p.1 (E p) g = p.2 * E p g := by
    have hall : ∀ᵐ g ∂Z.μ, ∀ s, ∫ p in P s, (AdjointMulConvolutionSum Z m β p.1 (E p) g - p.2 * E p g) ∂ν = 0 := by
      rw [ae_all_iff]; intro s
      filter_upwards [e3 _ (hind s)] with g hg
      obtain ⟨hi1, he1⟩ := st2 _ (hind s) g
      rw [← integral_indicator (hPm s)]
      have : (P s).indicator (fun p => AdjointMulConvolutionSum Z m β p.1 (E p) g - p.2 * E p g) =
          fun p => (P s).indicator (fun _ => (1 : ℂ)) p * AdjointMulConvolutionSum Z m β p.1 (E p) g -
            (P s).indicator (fun _ => (1 : ℂ)) p * (p.2 * E p g) := by
        funext p; by_cases hp : p ∈ P s <;> simp [hp]
      rw [this, integral_sub hi1 hg.1, he1, e2 _ (hind s) g, hg.2, sub_self]
    filter_upwards [hall, e3 _ hBM1] with g hg hg1
    have hi := (st2 1 hBM1 g).1.sub hg1.1
    have hi' : Integrable (fun p => AdjointMulConvolutionSum Z m β p.1 (E p) g - p.2 * E p g) ν :=
      hi.congr (Filter.Eventually.of_forall fun p => by simp)
    filter_upwards [hPdet ν _ hi' hg] with p hp
    exact sub_eq_zero.1 hp
  have hmeas : MeasurableSet {q : (Dat k × ℂ) × RamanujanSelberg.G k r | AdjointMulConvolutionSum Z m β q.1.1 (E q.1) q.2 = q.1.2 * E q.1 q.2} := by
    have e : (fun q : (Dat k × ℂ) × RamanujanSelberg.G k r => AdjointMulConvolutionSum Z m β q.1.1 (E q.1) q.2) =
        fun q => ∑ j, star (m j q.1.1) * Z.R (fun g => star (β j g⁻¹)) (Nt q.1) q.2 := by
      funext q; exact hKN q.1 q.2
    have hRj : ∀ j, Measurable fun q : (Dat k × ℂ) × RamanujanSelberg.G k r => Z.R (fun g => star (β j g⁻¹)) (Nt q.1) q.2 :=
      fun j => (loc_R Z ν Nt hNm hlocN _ (hβc' j) (hβs' j)).1
    have hmj : ∀ j, Measurable fun q : (Dat k × ℂ) × RamanujanSelberg.G k r => star (m j q.1.1) := fun j =>
      continuous_star.measurable.comp ((hmβ j).1.1.comp (measurable_fst.comp measurable_fst))
    refine measurableSet_eq_fun ?_ ((measurable_snd.comp measurable_fst).mul hF.1)
    rw [e]
    exact Finset.measurable_sum _ fun j _ => (hmj j).mul (hRj j)
  filter_upwards [(Measure.ae_ae_comm (μ := ν) (ν := Z.μ)
    (p := fun p g => AdjointMulConvolutionSum Z m β p.1 (E p) g = p.2 * E p g) hmeas).2 h5] with p hp
  filter_upwards [hp] with g hg
  simp only [Pi.smul_apply, smul_eq_mul]
  exact hg

theorem kfVer : ArtinGalois.AutomorphicHeckeAnalysis.FibreFamily.MeasurableFibreFamilyExists := kfVer_of kfGr kfEq

end ArtinGaloisProofs.SmoothingAdjointKey
