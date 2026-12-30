import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.ArchimedeanQuotient
import Gln.Functoriality.SmallRank.LFunctions.GammaStability.HessenbergKrylov
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.ProductHaarMeasure
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.LogEulerProduct
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.CongruenceSubgroupGenerators
import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.WhittakerBounds
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IrreducibleProducts
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FactorsFromGamma
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TrivialCharacter
section
open MeasureTheory Filter Topology Complex Set NumberField Matrix
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.GL2ConverseAnalysis
open AutomorphicRepresentationsGL
theorem hol {X : Type} [MeasurableSpace X] {μ : Measure X} {l : X → ℝ} (ml : Measurable l) {Φ : X → ℂ} {α : ℝ}
    (m : AEStronglyMeasurable Φ μ) (h : ∀ σ : ℝ, α < σ → Integrable (fun x => ‖Φ x‖ * Real.exp (σ * l x)) μ) :
    DifferentiableOn ℂ (fun s => ∫ x, Φ x * cexp (s * l x) ∂μ) {s | α < s.re} ∧
    ∀ a b : ℝ, α < a → ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖∫ x, Φ x * cexp (s * l x) ∂μ‖ ≤ C := by
  have n : ∀ (s : ℂ) x, ‖Φ x * cexp (s * l x)‖ = ‖Φ x‖ * Real.exp (s.re * l x) := fun s x => by simp [norm_exp]
  have ex : ∀ {a b σ : ℝ} (t : ℝ), a ≤ σ → σ ≤ b → Real.exp (σ * t) ≤ Real.exp (a * t) + Real.exp (b * t) := fun {a b σ} t p q => by
    rcases le_total 0 t with k | k
    · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 (by nlinarith))
    · exact le_add_of_le_of_nonneg (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
  have ms : ∀ s : ℂ, AEStronglyMeasurable (fun x => Φ x * cexp (s * l x)) μ := fun s =>
    m.mul (by fun_prop : Measurable _).aestronglyMeasurable
  refine ⟨fun s hs => ?_, fun a b ha => ⟨∫ x, ‖Φ x‖ * Real.exp (a * l x) + ‖Φ x‖ * Real.exp (max a b * l x) ∂μ, fun s p q =>
    norm_integral_le_of_norm_le ((h a ha).add (h _ (ha.trans_le (le_max_left _ _)))) (.of_forall fun x => by
      rw [n, ← mul_add]; gcongr; exact ex _ p (q.trans (le_max_right _ _)))⟩⟩
  have hs : α < s.re := hs
  set d := (s.re - α) / 3 with hd
  have d0 : 0 < d := by linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun z x => Φ x * (cexp (z * l x) * l x))
    (bound := fun x => d⁻¹ * 2 * (‖Φ x‖ * Real.exp ((s.re - 2 * d) * l x) + ‖Φ x‖ * Real.exp ((s.re + 2 * d) * l x)))
    (Metric.ball_mem_nhds s d0) (.of_forall ms) ((h _ hs).mono' (ms s) (.of_forall fun x => (n s x).le))
    (m.mul (by fun_prop : Measurable _).aestronglyMeasurable) (.of_forall fun x z hz => ?_)
    (((h _ (by linarith)).add (h _ (by linarith))).const_mul _)
    (.of_forall fun x z _ => ?_)).2.differentiableAt.differentiableWithinAt
  · have r : |z.re - s.re| < d := by simpa using (abs_re_le_norm (z - s)).trans_lt (mem_ball_iff_norm.1 hz)
    rw [abs_lt] at r
    have t : |l x| ≤ d⁻¹ * (Real.exp (d * l x) + Real.exp (-d * l x)) := by
      rw [le_inv_mul_iff₀ d0, ← abs_of_pos d0, ← abs_mul, abs_of_pos d0, abs_le]
      constructor <;> nlinarith [Real.add_one_le_exp (d * l x), Real.add_one_le_exp (-d * l x), Real.exp_pos (d * l x),
        Real.exp_pos (-d * l x)]
    have a1 := ex (a := s.re - 2 * d) (b := s.re + 2 * d) (σ := z.re + d) (l x) (by linarith) (by linarith)
    have a2 := ex (a := s.re - 2 * d) (b := s.re + 2 * d) (σ := z.re + -d) (l x) (by linarith) (by linarith)
    rw [add_mul z.re, Real.exp_add] at a1 a2
    rw [← mul_assoc, norm_mul, n, norm_real, Real.norm_eq_abs, ← mul_add, mul_left_comm _ ‖Φ x‖, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc _ ≤ Real.exp (z.re * l x) * (d⁻¹ * (Real.exp (d * l x) + Real.exp (-d * l x))) := by gcongr
      _ = d⁻¹ * (Real.exp (z.re * l x) * Real.exp (d * l x) + Real.exp (z.re * l x) * Real.exp (-d * l x)) := by ring
      _ ≤ _ := by rw [mul_assoc d⁻¹]; gcongr; linarith
  · exact ((hasDerivAt_id z).mul_const _).cexp.const_mul _ |>.congr_deriv (by simp)
section loc
variable {𝕜 : Type} [RCLike 𝕜] [MeasureSpace 𝕜] [BorelSpace 𝕜] [(volume : Measure 𝕜).IsAddHaarMeasure]
def en (g : GL (Fin 1) 𝕜) : 𝕜 := g.val 0 0
theorem glOneEntry_mul (g h : GL (Fin 1) 𝕜) : en (g * h) = en g * en h := by simp [en, mul_apply]
theorem glOneEntry_ne_zero (g : GL (Fin 1) 𝕜) : en g ≠ 0 := by simpa [en, det_unique] using g.det_ne_zero
def un (x : 𝕜) : GL (Fin 1) 𝕜 := if h : x = 0 then 1 else GeneralLinearGroup.scalar _ (Units.mk0 x h)
theorem en_un_eq_of_ne_zero {x : 𝕜} (h : x ≠ 0) : en (un x) = x := by simp [en, un, h]
theorem glOneEntry_injective : Function.Injective (en : GL (Fin 1) 𝕜 → 𝕜) := fun g h e => by
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact e
theorem continuous_glOneEntry : Continuous (en : GL (Fin 1) 𝕜 → 𝕜) := Units.continuous_val.matrix_elem 0 0
theorem range_en_eq_compl_zero : range (en : GL (Fin 1) 𝕜 → 𝕜) = {0}ᶜ := Set.ext fun x =>
  ⟨by rintro ⟨g, rfl⟩; exact glOneEntry_ne_zero g, fun h => ⟨_, en_un_eq_of_ne_zero h⟩⟩
theorem isOpenEmbedding_glOneEntry : IsOpenEmbedding (en : GL (Fin 1) 𝕜 → 𝕜) := by
  refine ⟨⟨⟨?_⟩, glOneEntry_injective⟩, by rw [range_en_eq_compl_zero]; exact isOpen_compl_singleton⟩
  refine le_antisymm continuous_glOneEntry.le_induced ?_
  rw [← continuous_id_iff_le]
  let : TopologicalSpace (GL (Fin 1) 𝕜) := .induced en inferInstance
  have c : Continuous (en : GL (Fin 1) 𝕜 → 𝕜) := continuous_induced_dom
  refine Units.continuous_iff.2 ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩ <;>
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  · exact c
  · exact (c.inv₀ glOneEntry_ne_zero).congr fun g => (eq_inv_of_mul_eq_one_left (by rw [← glOneEntry_mul]; simp [en]) : en g⁻¹ = _).symm
theorem ex_eta [MeasurableSpace (GL (Fin 1) 𝕜)] [BorelSpace (GL (Fin 1) 𝕜)]
    (hs : ∀ t : 𝕜, t ≠ 0 → Measure.map (t * ·) volume = ENNReal.ofReal (‖t‖ ^ (-dk 𝕜)) • (volume : Measure 𝕜)) :
    ∃ η : Measure (GL (Fin 1) 𝕜), η.IsHaarMeasure ∧ ∀ F : 𝕜 → ℂ,
      (Integrable (fun x => F x * (‖x‖ ^ (-dk 𝕜) : ℝ)) → Integrable (fun g => F (en g)) η) ∧
      ∫ g, F (en g) ∂η = ∫ x, F x * (‖x‖ ^ (-dk 𝕜) : ℝ) := by
  let w : 𝕜 → NNReal := fun x => ‖x‖₊ ^ (-dk 𝕜)
  have mw : Measurable w := by fun_prop
  let m : Measure 𝕜 := volume.withDensity fun x => w x
  have E := (isOpenEmbedding_glOneEntry (𝕜 := 𝕜)).measurableEmbedding
  have ae : ∀ᵐ x ∂m, x ∈ range (en : GL (Fin 1) 𝕜 → 𝕜) := by
    rw [range_en_eq_compl_zero]; exact withDensity_absolutelyContinuous _ _ (by simp [ae_iff])
  have mp : (m.comap en).map en = m := by rw [E.map_comap, Measure.restrict_eq_self_of_ae_mem ae]
  have inv : ∀ t : 𝕜, t ≠ 0 → m.map (t * ·) = m := fun t t0 => by
    refine Measure.ext fun A hA => ?_
    have mt : Measurable fun x : 𝕜 => t * x := by fun_prop
    rw [Measure.map_apply mt hA, withDensity_apply _ (mt hA), withDensity_apply _ hA, ← lintegral_indicator (mt hA),
      ← lintegral_indicator hA]
    have := lintegral_map (μ := volume) (mw.coe_nnreal_ennreal.indicator hA) mt
    rw [hs t t0, lintegral_smul_measure, smul_eq_mul] at this
    have p : ENNReal.ofReal (‖t‖ ^ (-dk 𝕜)) ≠ 0 := by simpa using Real.rpow_pos_of_pos (norm_pos_iff.2 t0) _
    rw [← ENNReal.mul_right_inj p ENNReal.ofReal_ne_top, this, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    by_cases k : t * x ∈ A
    · rw [indicator_of_mem k, indicator_of_mem (show x ∈ (t * ·) ⁻¹' A from k), ENNReal.ofReal, ← ENNReal.coe_mul]
      congr 1; ext; simp [w, NNReal.mul_rpow, Real.rpow_nonneg]
    · rw [indicator_of_notMem k, indicator_of_notMem (show x ∉ (t * ·) ⁻¹' A from k), mul_zero]
  have li : (m.comap en).IsMulLeftInvariant := ⟨fun g => E.map_injective (by
    rw [Measure.map_map E.measurable (by fun_prop), show en ∘ (g * ·) = (en g * ·) ∘ en from funext (glOneEntry_mul g),
      ← Measure.map_map (by fun_prop) E.measurable, mp, inv _ (glOneEntry_ne_zero g)])⟩
  have sub : Metric.closedBall (1 : 𝕜) (1 / 2) ⊆ range en := fun x hx => by
    rw [range_en_eq_compl_zero]; rintro rfl; norm_num at hx
  have vb : (m.comap en) (en ⁻¹' Metric.closedBall (1 : 𝕜) (1 / 2)) = ∫⁻ x in Metric.closedBall (1 : 𝕜) (1 / 2), w x := by
    rw [E.comap_apply, image_preimage_eq_of_subset sub, withDensity_apply _ measurableSet_closedBall]
  have cw : ContinuousOn (fun x : 𝕜 => ‖x‖ ^ (-dk 𝕜)) (Metric.closedBall (1 : 𝕜) (1 / 2)) :=
    continuous_norm.continuousOn.rpow_const fun x hx => .inl (by have := sub hx; rw [range_en_eq_compl_zero] at this; simpa using this)
  refine ⟨m.comap en, Measure.isHaarMeasure_of_isCompact_nonempty_interior _ _
    (isOpenEmbedding_glOneEntry.isInducing.isCompact_preimage' (isCompact_closedBall 1 (1 / 2)) sub)
    ⟨1, mem_interior_iff_mem_nhds.2 (continuous_glOneEntry.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds_of_mem (by simp [en])))⟩
    ?_ ?_, fun F => ⟨fun h => ?_, ?_⟩⟩
  · rw [vb, Ne, lintegral_eq_zero_iff mw.coe_nnreal_ennreal]
    intro k
    have : ∀ᵐ x ∂volume.restrict (Metric.closedBall (1 : 𝕜) (1 / 2)), False := by
      filter_upwards [k, ae_restrict_mem measurableSet_closedBall] with x a b
      have := sub b; rw [range_en_eq_compl_zero] at this
      exact (Real.rpow_pos_of_pos (norm_pos_iff.2 this) _).ne' (congrArg NNReal.toReal (ENNReal.coe_eq_zero.1 a))
    simp at this
    exact (Metric.measure_closedBall_pos volume (1 : 𝕜) (by norm_num : (0 : ℝ) < 2⁻¹)).ne' this
  · rw [vb]
    exact ((hasFiniteIntegral_iff_ofNNReal).1 (cw.integrableOn_compact (isCompact_closedBall _ _)).2).ne
  · rw [← Function.comp_def, ← E.integrable_map_iff, mp, integrable_withDensity_iff_integrable_smul mw]
    simpa [w, NNReal.smul_def, mul_comm] using h
  · rw [← E.integral_map, mp, integral_withDensity_eq_integral_smul mw]
    simp [w, NNReal.smul_def, mul_comm]
end loc
end BaseChangeAndInduction.GL2ConverseAnalysis
end
end
section
open MeasureTheory Filter Topology Complex Set NumberField Matrix Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.GL2ConverseAnalysis
open AutomorphicRepresentationsGL RankinSelbergTheory RankinSelbergTheory.LocalIntegrandEulerProduct SymplecticTransfer
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (mN lR Cv QuotientZetaIntegral Xs quot_iff poly_ev continuous_normDetPow)
open SymplecticTransfer.E2 (normDetPow_mul normDetPow_of_mem_integralGL)
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [NumberField K] {v : RankinSelbergTheory.Pl K}
def cg (χ : Hecke K) (v : RankinSelbergTheory.Pl K) (g : GLv (Fin 1) v) : ℂ := χ.loc v (GeneralLinearGroup.det g)
def LocalMellinIntegrand (H : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin 1) v → ℂ) (χ : Hecke K) (s : ℂ) (v : RankinSelbergTheory.Pl K) (g : GLv (Fin 1) v) : ℂ :=
  H v g * cg χ v g * E2.nd (s - 1 / 2) g
def fI (f : ArchimedeanGL₃ K 1 → ℂ) (χ : Hecke K) (s : ℂ) (x : ArchimedeanGL₃ K 1) : ℂ :=
  f x * χ.χ (adelicDet ((x, 1) : G K 1)) * (adI x : ℂ) ^ (s - 1 / 2)
theorem unitriangular_gl_one_eq_one {A : Type} [CommRing A] {u : GL (Fin 1) A} (h : UniT u) : u = 1 := by
  ext i j; exact h i j (Subsingleton.elim j i).le
theorem cg_cont (χ : Hecke K) : Continuous (cg χ v) :=
  Units.continuous_val.comp ((χ.loc_cont v).comp GeneralLinearGroup.continuous_det)
theorem cg_mul (χ : Hecke K) (g h) : cg χ v (g * h) = cg χ v g * cg χ v h := by simp [cg]
theorem cg_K {χ : Hecke K} (u : χ.Unr v) {k} (hk : k ∈ IntegralGLSubgroup v (Fin 1)) : cg χ v k = 1 := by
  exact congrArg Units.val (u (GeneralLinearGroup.det k) (norm_det_K hk))
theorem cg_t (χ : Hecke K) (μ : Fin 1 → ℤ) : cg χ v (tμ 1 v μ) = (χ.loc v (unif v) : ℂ) ^ μ 0 := by
  rw [cg, ← Units.val_zpow_eq_zpow_val, ← map_zpow]; congr 2; ext; simp [tμ, dg]
theorem cg_aeStronglyMeasurable (χ : Hecke K) : AeS (cg χ) := (LocalCoefficients.BaseChangeRankOne.unr_ae χ).mono fun v u =>
  ⟨by simp [cg], fun k hk g => by rw [cg_mul, cg_K u hk, mul_one]⟩
theorem cg_cs {χ : Hecke K} (u : χ.Unr v) (ψ) : IsCasselmanShalika ψ (fun _ => (χ.loc v (unif v) : ℂ)) (cg χ v) :=
  cs_of (fun k hk g => by rw [cg_mul, cg_K u hk, mul_one]) (fun u hu g => by rw [unitriangular_gl_one_eq_one hu, superdiagSum_one₂]; simp) fun μ => by
    rw [cg_t]; simp [δnh, LocalHarmonicAnalysis.Sph.dominantSchur, Subsingleton.antitone, schur, lastZ, hc, show eA 1 ℤ ⬝ᵥ μ = μ 0 by simp [eA, dotProduct]]
theorem chi_fac (χ : Hecke K) (g : G K 1) : (χ.χ (adelicDet g) : ℂ) = χ.χ (adelicDet ((g.1, 1) : G K 1)) * ∏ᶠ v, cg χ v (cp v g.2) := by
  have f := finite_mulSupport_cp_of_aeS (cg_aeStronglyMeasurable χ) g.2
  have e : ∀ v, cg χ v (cp v g.2) = χ.loc v (WeilDeligneTheory.evI v (adelicDet g)) := fun v => by
    exact congrArg (fun u => (χ.loc v u : ℂ)) (Units.ext (RingHom.map_det (ev v) g.2.val).symm)
  rw [LocalCoefficients.BaseChangeRankOne.split, LocalCoefficients.BaseChangeRankOne.fin_prod χ f.toFinset _ fun v hv => Units.ext (by rw [← e]; simpa using hv), finprod_eq_prod _ f]
  simp only [e, Units.val_mul, Units.coe_prod]
  congr 3; simp [adelicDet]
theorem aeS_FL_of_aeS {H} (h : AeS H) (χ : Hecke K) (s) : AeS (LocalMellinIntegrand H χ s) := (h.and (cg_aeStronglyMeasurable χ)).mono fun v a =>
  ⟨by simp [LocalMellinIntegrand, a.1.1, a.2.1, E2.nd], fun k hk g => by simp only [LocalMellinIntegrand, a.1.2 k hk, a.2.2 k hk, normDetPow_mul, normDetPow_of_mem_integralGL _ hk, mul_one]⟩
theorem pW_mul_hecke_det_eq_pW_fI_FL {H} (h : AeS H) (f) (χ : Hecke K) (s) (g : G K 1) :
    pW f H g * χ.χ (adelicDet g) * (ad g : ℂ) ^ (s - 1 / 2) = pW (fI f χ s) (LocalMellinIntegrand H χ s) g := by
  have h1 := finite_mulSupport_cp_of_aeS h g.2
  have h2 := finite_mulSupport_cp_of_aeS (cg_aeStronglyMeasurable χ) g.2
  have h3 := finite_mulSupport_cp_of_aeS (localFactor_aestronglyMeasurable (s - 1 / 2)) g.2
  rw [pW, pW, chi_fac, ad_cpow, fI, show (fun v => LocalMellinIntegrand H χ s v (cp v g.2)) =
    fun v => H v (cp v g.2) * cg χ v (cp v g.2) * DetNormPower₂ (s - 1 / 2) v (cp v g.2) from rfl,
    finprod_mul_distrib ((h1.union h2).subset (Function.mulSupport_mul _ _)) h3, finprod_mul_distrib h1 h2]
  ring
theorem continuous_mellinIntegrand {f} (c : Continuous f) (χ : Hecke K) (s) : Continuous (fI f χ s) := by
  have d : Continuous fun x : ArchimedeanGL₃ K 1 => adelicDet ((x, 1) : G K 1) := continuous_adelicDet.comp (by fun_prop)
  exact (c.mul (Units.continuous_val.comp (χ.cont.comp d))).mul
    ((continuous_ofReal.comp (continuous_ideleNorm₃.comp d)).cpow continuous_const fun x => .inl (ideleNorm_pos₂ _))
theorem fd_univ (μ : Measure (G K 1)) : IsRationalFundamentalDomain 0 μ univ := by
  have e : ∀ g : ΓR K 1 0, g = 1 := by
    rintro ⟨_, γ, h, rfl⟩
    refine Subtype.ext ((congrArg (rationalToAdelicGL₄ K (Fin 1)) (?_ : γ = 1)).trans (map_one _))
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simpa using h 0 0 le_rfl le_rfl
  exact IsFundamentalDomain.mk' .univ fun x => ⟨1, trivial, fun g _ => e g⟩
theorem zeta {μ : Measure (G K 1)} {ν c} (E : IsEulerConstant μ univ ν c) {f H} (cf : Continuous f) (cH : ∀ v, Continuous (H v)) (h : AeS H)
    (χ : Hecke K) (s) (i : Integrable (fI f χ s) ν) (iF : ∀ v, Integrable (LocalMellinIntegrand H χ s v) (mN 1 v))
    (sm : Summable fun v => (∫ g, ‖LocalMellinIntegrand H χ s v g‖ ∂mN 1 v) - 1) {a} (p : HasProd (fun v => intN (LocalMellinIntegrand H χ s v)) a) :
    Integrable (fun g => pW f H g * χ.χ (adelicDet g) * (ad g : ℂ) ^ (s - 1 / 2)) μ ∧
      ∫ g, pW f H g * χ.χ (adelicDet g) * (ad g : ℂ) ^ (s - 1 / 2) ∂μ = c * (∫ x, fI f χ s x ∂ν) * a := by
  simp only [pW_mul_hecke_det_eq_pW_fI_FL h]
  obtain ⟨e1, e2⟩ := E _ (LocalMellinIntegrand H χ s) (continuous_mellinIntegrand cf χ s) (fun u hu g => by
      rw [show u = 1 from Prod.ext (funext fun w => unitriangular_gl_one_eq_one (hu.1 w)) (funext fun w => unitriangular_gl_one_eq_one (hu.2 w)), one_mul])
    (fun v => ((cH v).mul (cg_cont χ)).mul (continuous_normDetPow _)) (fun v u hu g => by rw [unitriangular_gl_one_eq_one hu, one_mul]) (aeS_FL_of_aeS h χ s)
  have I := e2 i iF sm
  refine ⟨integrableOn_univ.1 I, ?_⟩
  by_cases f0 : fI f χ s = 0
  · simp [pW, f0]
  by_cases F0 : ∀ v, LocalMellinIntegrand H χ s v ≠ 0
  · obtain ⟨-, -, a', x, y⟩ := e1 I f0 F0
    rwa [Measure.restrict_univ, x.unique p] at y
  · obtain ⟨v, hv⟩ := not_forall_not.1 F0
    rw [p.unique (hasProd_zero_of_exists_eq_zero ⟨v, by simp [hv, intN]⟩)]
    simp [pW_eq_zero_of_local_eq_zero (aeS_FL_of_aeS h χ s) _ hv]
def ind (m : ℤ) (g : GLv (Fin 1) v) : ℂ := if ‖g.val.det‖ = qv v ^ (-m) then 1 else 0
theorem ind_cont (m : ℤ) : Continuous (ind (v := v) m) := by
  have := ((SymplecticTransfer.E2.fSmooth_nd (v := v) (n := 1) 1).isLocallyConstant.comp fun z => if z = ((qv v ^ (-m) : ℝ) : ℂ) then (1 : ℂ) else 0).continuous
  refine this.congr fun g => ?_
  simp only [Function.comp, E2.nd, cpow_one, ofReal_inj, ind]
theorem ind_t (m : ℤ) (μ) {k} (hk : k ∈ IntegralGLSubgroup v (Fin 1)) : ind m (tμ 1 v μ * k) = if μ = fun _ => m then 1 else 0 := by
  rw [ind, Units.val_mul, det_mul, norm_mul, norm_det_K hk, mul_one, norm_det_tμ]
  simp [zpow_right_inj₀ (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne', funext_iff, Fin.forall_fin_one]
theorem indicator_convergence {χ : Hecke K} (u : ∀ a, ‖(χ.χ a : ℂ)‖ = 1) (m : ℤ) : Cv fun g => ind (v := v) m g * cg χ v g :=
  ⟨(ind_cont m).mul (cg_cont χ), fun u hu g => by rw [unitriangular_gl_one_eq_one hu, one_mul], m.natAbs, 1, 1, le_rfl, fun μ k hk => by
    simp only [ind_t m μ hk]
    split_ifs with e
    · subst e; exact ⟨fun _ _ => by simp only []; omega, by simp [cg, χ.loc_apply, u]⟩
    · simp⟩
theorem ind_int {χ : Hecke K} (u : χ.Unr v) (m : ℤ) (z : ℂ) : intN (fun g => ind (v := v) m g * cg χ v g * E2.nd z g) =
    ((χ.loc v (unif v) : ℂ) * (qv v : ℂ) ^ (-z)) ^ m := by
  rw [intN, tsum_eq_single (fun _ => m) fun μ e => by simp [ind_t m μ (Subtype.prop _), e]]
  simp only [ind_t m _ (Subtype.prop _), cg_mul, cg_K u (Subtype.prop _), normDetPow_mul, normDetPow_of_mem_integralGL _ (Subtype.prop _), cg_t, normDetPow_torus, integral_const_integralGL]
  simp [δnh, mul_zpow, Xs]
theorem inv_one_sub_pow_four_sub_one_le {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1 / 2) : (1 - x)⁻¹ ^ (2 * 2) - 1 ≤ 30 * x := by
  have a : (1 - x)⁻¹ ≤ 1 + 2 * x := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  have b : (1 - x)⁻¹ ^ (2 * 2) ≤ (1 + 2 * x) ^ (2 * 2) := pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) a _
  nlinarith [mul_nonneg h0 h0, mul_le_mul h h h0 (by norm_num), mul_nonneg h0 (mul_nonneg h0 h0)]
structure Side (S : Finset (RankinSelbergTheory.Pl K)) (ψ : ∀ v : RankinSelbergTheory.Pl K, AddChar (Fv K v) Circle) (W : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin 2) v → ℂ)
    (χ : Hecke K) (P : RankinSelbergTheory.Pl K → ℂ[X]) (e : RankinSelbergTheory.Pl K → ℂ → ℂ) (E : ℂ → ℂ) : Prop where
  u : ∀ a, ‖(χ.χ a : ℂ)‖ = 1
  ur : ∀ v ∈ S, χ.Unr v
  cv : ∀ v ∉ S, Continuous (W v) ∧ Cv fun g => W v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two g) * cg χ v g
  qt : ∀ v ∉ S, P v ≠ 0 ∧ Quot v (P v) (QuotientZetaIntegral (1 / 2) fun g => W v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two g) * cg χ v g) (e v)
  cs : ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ v in cofinite, ∃ α, IsCasselmanShalika (ψ v) α (W v) ∧ (∀ i, α i ≠ 0 ∧ ‖α i‖ ≤ qv v ^ b) ∧
    P v = rankinSelbergEulerPolynomial α fun _ : Fin 1 => (χ.loc v (unif v) : ℂ)
  hp : ∀ᶠ s in lR, HasProd (fun v : {v // v ∉ S} => (evq v.1 (P v) s)⁻¹) (E s)
def HS (S : Finset (RankinSelbergTheory.Pl K)) (m : RankinSelbergTheory.Pl K → ℤ) (W : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin 2) v → ℂ) (v : RankinSelbergTheory.Pl K) (g : GLv (Fin 1) v) : ℂ :=
  if v ∈ S then ind (m v) g else W v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two g)
theorem Side.main {S ψ W} {χ : Hecke K} {P e E} (D : Side S ψ W χ P e E) (m) : ∃ T : Finset (RankinSelbergTheory.Pl K), Disjoint S T ∧
    (∀ v ∉ S, v ∉ T → e v = 1) ∧ ∀ᶠ s in lR, (∀ v, Integrable (LocalMellinIntegrand (HS S m W) χ s v) (mN 1 v)) ∧
    (Summable fun v => (∫ g, ‖LocalMellinIntegrand (HS S m W) χ s v g‖ ∂mN 1 v) - 1) ∧ HasProd (fun v => intN (LocalMellinIntegrand (HS S m W) χ s v))
      (E s * (∏ v ∈ T, e v s) * ∏ u ∈ S, ((χ.loc u (unif u) : ℂ) * (qv u : ℂ) ^ (-(s - 1 / 2))) ^ m u) := by
  obtain ⟨b, b0, hb⟩ := D.cs
  have fin := eventually_cofinite.1 (hb.and (LocalCoefficients.BaseChangeRankOne.unr_ae χ))
  let T := fin.toFinset \ S
  have nS : ∀ s, ∀ v ∉ S, LocalMellinIntegrand (HS S m W) χ s v = fun g => W v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two g) * cg χ v g * E2.nd (s - 1 / 2) g :=
    fun s v h => funext fun g => by simp only [LocalMellinIntegrand, HS, if_neg h]
  have iS : ∀ s, ∀ v ∈ S, LocalMellinIntegrand (HS S m W) χ s v = fun g => ind (m v) g * cg χ v g * E2.nd (s - 1 / 2) g :=
    fun s v h => funext fun g => by simp only [LocalMellinIntegrand, HS, if_pos h]
  have gd : ∀ v ∉ S, v ∉ T → ∀ s : ℂ, 2 * b + 2 ≤ s.re → Integrable (LocalMellinIntegrand (HS S m W) χ s v) (mN 1 v) ∧
      |(∫ g, ‖LocalMellinIntegrand (HS S m W) χ s v g‖ ∂mN 1 v) - 1| ≤ 30 * qv v ^ (-2 : ℝ) ∧
      intN (LocalMellinIntegrand (HS S m W) χ s v) = (evq v (P v) s)⁻¹ ∧ evq v (P v) s ≠ 0 := fun v h1 h2 s hs => by
    obtain ⟨⟨α, c, a, p⟩, u⟩ : _ ∧ _ := by_contra fun k => h2 (Finset.mem_sdiff.2 ⟨fin.mem_toFinset.2 k, h1⟩)
    have F := isUnramifiedIntegrand_of_lt c (cg_cs u (ψ v)) one_lt_two
    norm_num at F
    have q1 := (one_lt_residueCard₇ v).le
    have n1 : ‖(χ.loc v (unif v) : ℂ)‖ = 1 := by rw [χ.loc_apply, D.u]
    have x : (qv v ^ b) ^ 2 * qv v ^ (-s.re) ≤ qv v ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (residueCard_pos₃ v).le, ← Real.rpow_add (residueCard_pos₃ v)]
      exact Real.rpow_le_rpow_of_exponent_le q1 (by push_cast; linarith)
    have y : qv v ^ (-2 : ℝ) ≤ 1 / 2 := by
      rw [Real.rpow_neg (residueCard_pos₃ v).le, one_div]; exact inv_anti₀ two_pos (by norm_num; nlinarith [two_le_residueCard₃ v])
    have l : (qv v ^ b) ^ 2 * qv v ^ (-s.re) < 1 := by linarith
    have β1 : ∀ _ : Fin 1, ‖(χ.loc v (unif v) : ℂ)‖ ≤ qv v ^ b := fun _ => n1 ▸ Real.one_le_rpow q1 b0
    have bb : ∀ i, ∀ _ : Fin 1, ‖α i * (χ.loc v (unif v) : ℂ)‖ < qv v ^ s.re := fun i _ => by
      rw [norm_mul, n1, mul_one]; exact (a i).2.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (one_lt_residueCard₇ v) (by linarith))
    have r := F.real one_le_two (fun i => (a i).1) (fun _ => Units.ne_zero _) (fun i => (a i).2) β1 l
    rw [nS s v h1, evq, p, rankinSelbergEulerPolynomial_eval]
    refine ⟨by simpa using F.int one_le_two (fun i => (a i).1) (fun _ => Units.ne_zero _) (fun i => (a i).2) β1 l, ?_,
      by simpa [QuotientZetaIntegral] using F.zt one_le_two (fun i => (a i).1) (fun _ => Units.ne_zero _) bb, ?_⟩
    · have := inv_one_sub_pow_four_sub_one_le (by have := residueCard_pos₃ v; positivity) (x.trans y)
      rw [one_div, abs_of_nonneg (by linarith [r.1])]; linarith [r.2]
    · refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => one_sub_ne ?_
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v), neg_re, Real.rpow_neg (residueCard_pos₃ v).le,
        mul_inv_lt_iff₀ (Real.rpow_pos_of_pos (residueCard_pos₃ v) _), one_mul]
      exact bb i j
  have big : ∀ᶠ s in lR, 2 * b + 2 ≤ s.re := tendsto_comap.eventually_ge_atTop _
  have zt : ∀ s, ∀ v ∉ S, intN (LocalMellinIntegrand (HS S m W) χ s v) = QuotientZetaIntegral (1 / 2) (fun g => W v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two g) * cg χ v g) s :=
    fun s v h => by rw [nS s v h]; rfl
  refine ⟨T, Finset.disjoint_sdiff, fun v h1 h2 => C4.ext_lR (quot_ent (D.qt v h1).2).1 (differentiable_const 1) ?_, ?_⟩
  · filter_upwards [big, (quot_iff.1 (D.qt v h1).2).2] with s a c
    rw [c, ← zt s v h1, (gd v h1 h2 s a).2.2.1]; exact inv_mul_cancel₀ (gd v h1 h2 s a).2.2.2
  have hT : ∀ v ∈ T, v ∉ S := fun v h => (Finset.mem_sdiff.1 h).2
  filter_upwards [big, D.hp, (eventually_all_finset S).2 fun v _ => (indicator_convergence (v := v) D.u (m v)).int (1 / 2),
    (eventually_all_finset T).2 fun v h => (((D.cv v (hT v h)).2.int (1 / 2)).and (quot_iff.1 (D.qt v (hT v h)).2).2).and
      (poly_ev (v := v) (D.qt v (hT v h)).1)] with s a p c d
  refine ⟨fun v => ?_, ?_, ?_⟩
  · by_cases h1 : v ∈ S
    · rw [iS s v h1]; exact c v h1
    by_cases h2 : v ∈ T
    · rw [nS s v h1]; exact (d v h2).1.1
    · exact (gd v h1 h2 s a).1
  · refine .of_norm_bounded_eventually ((UnitaryConverseTheorem.EulerProductLogSums.sum_q (K := K) (s := 2) one_lt_two).mul_left 30) ?_
    filter_upwards [S.eventually_cofinite_notMem, T.eventually_cofinite_notMem] with v h1 h2
    exact (gd v h1 h2 s a).2.1
  · have p1 : HasProd (fun v => if v ∈ S then 1 else (evq v (P v) s)⁻¹) (E s) := by
      rw [← hasProd_subtype_iff_of_mulSupport_subset (s := {v | v ∉ S}) fun v h k => h (if_pos k)]
      exact p.congr_fun fun v => if_neg v.2
    have p2 := hasProd_prod_of_ne_finset_one (L := .unconditional _) (s := T) (f := fun v => if v ∈ T then e v s else 1)
      fun v h => if_neg h
    have p3 := hasProd_prod_of_ne_finset_one (L := .unconditional _) (s := S) (f := fun u => if u ∈ S then
      ((χ.loc u (unif u) : ℂ) * (qv u : ℂ) ^ (-(s - 1 / 2))) ^ m u else 1) fun v h => if_neg h
    rw [Finset.prod_ite_mem, Finset.inter_self] at p2 p3
    refine ((p1.mul p2).mul p3).congr_fun fun v => ?_
    by_cases h1 : v ∈ S
    · rw [iS s v h1, ind_int (D.ur v h1), if_pos h1, if_pos h1, if_neg fun k => hT v k h1]; simp
    by_cases h2 : v ∈ T
    · rw [zt s v h1, if_neg h1, if_neg h1, if_pos h2, (d v h2).1.2, mul_one, mul_comm, mul_assoc]
      exact (mul_right_eq_self₀.2 (.inl (mul_inv_cancel₀ (d v h2).2))).symm
    · rw [(gd v h1 h2 s a).2.2.1, if_neg h1, if_neg h1, if_neg h2]; simp
end BaseChangeAndInduction.GL2ConverseAnalysis
end
end
section
open MeasureTheory Filter Topology Complex Set NumberField Matrix
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.GL2ConverseAnalysis
open AutomorphicRepresentationsGL RankinSelbergTheory
section loc
variable {𝕜 : Type} [RCLike 𝕜] [MeasureSpace 𝕜] [BorelSpace 𝕜] [(volume : Measure 𝕜).IsAddHaarMeasure] {F μ : 𝕜 → ℂ} {α : ℝ}
def IsKirillovFunction (α : ℝ) (F : 𝕜 → ℂ) : Prop := Continuous (fun g : GL (Fin 1) 𝕜 => F (en g)) ∧
  ∀ σ : ℝ, α < σ → Integrable fun x : 𝕜 => ‖F x‖ * ‖x‖ ^ (dk 𝕜 * (σ - 1 / 2) - dk 𝕜)
theorem ae0 : ∀ᵐ x : 𝕜, x ≠ 0 := by simp [ae_iff]
theorem aestronglyMeasurable_of_continuous_glOne (c : Continuous fun g : GL (Fin 1) 𝕜 => F (en g)) : AEStronglyMeasurable F volume := by
  have : ContinuousOn F {0}ᶜ := by
    rw [← range_en_eq_compl_zero, ← image_univ]; exact isOpenEmbedding_glOneEntry.isInducing.continuousOn_image_iff.2 c.continuousOn
  simpa [Measure.restrict_eq_self_of_ae_mem (s := {0}ᶜ) ae0] using
    this.aestronglyMeasurable (μ := volume) (measurableSet_singleton 0).compl
theorem norm_cpow_eq_mul_cexp {x : 𝕜} (h : x ≠ 0) (s : ℂ) : (‖x‖ : ℂ) ^ (dk 𝕜 * (s - 1 / 2) - dk 𝕜) =
    (‖x‖ : ℂ) ^ (-(3 / 2 * dk 𝕜 : ℂ)) * cexp (s * (dk 𝕜 * Real.log ‖x‖ : ℝ)) := by
  have p := norm_pos_iff.2 h
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 p.ne'), cpow_def_of_ne_zero (ofReal_ne_zero.2 p.ne'), ← Complex.exp_add,
    ← ofReal_log p.le]
  congr 1; push_cast; ring
theorem integrable_and_integral_eq_localZeta (h : IsKirillovFunction α F) (c : Continuous fun g : GL (Fin 1) 𝕜 => μ (en g)) (u : ∀ x ≠ 0, ‖μ x‖ = 1) :
    DifferentiableOn ℂ (Zk F μ) {s | α < s.re} ∧ (∀ a b : ℝ, α < a → ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Zk F μ s‖ ≤ C) ∧
    ∀ s : ℂ, α < s.re → Integrable (fun x => F x * μ x * (‖x‖ : ℂ) ^ (dk 𝕜 * (s - 1 / 2)) * (‖x‖ ^ (-dk 𝕜) : ℝ)) ∧
      ∫ x, F x * μ x * (‖x‖ : ℂ) ^ (dk 𝕜 * (s - 1 / 2)) * (‖x‖ ^ (-dk 𝕜) : ℝ) = Zk F μ s := by
  have m := (aestronglyMeasurable_of_continuous_glOne h.1).mul (aestronglyMeasurable_of_continuous_glOne c)
  have mp : ∀ z : ℂ, AEStronglyMeasurable (fun x : 𝕜 => (‖x‖ : ℂ) ^ z) volume := fun z =>
    ((measurable_ofReal.comp measurable_norm).pow_const z).aestronglyMeasurable
  have H := hol (μ := volume) (l := fun x : 𝕜 => dk 𝕜 * Real.log ‖x‖) (by fun_prop) (α := α) (m.mul (mp (-(3 / 2 * dk 𝕜 : ℂ))))
    fun σ hσ => (h.2 σ hσ).congr (ae0.mono fun x x0 => by
      have := congrArg Norm.norm (norm_cpow_eq_mul_cexp x0 σ)
      rw [norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 x0), norm_mul, norm_exp] at this
      simp only [Pi.mul_apply, norm_mul, u x x0, mul_one, mul_assoc]
      congr 1; simpa using this)
  have e : Zk F μ = fun s => ∫ x, F x * μ x * (‖x‖ : ℂ) ^ (-(3 / 2 * dk 𝕜 : ℂ)) * cexp (s * (dk 𝕜 * Real.log ‖x‖ : ℝ)) :=
    funext fun s => integral_congr_ae (ae0.mono fun x x0 => by simp only [norm_cpow_eq_mul_cexp x0, mul_assoc])
  refine ⟨e ▸ H.1, e ▸ H.2, fun s hs => ?_⟩
  have q : ∀ᵐ x : 𝕜, F x * μ x * (‖x‖ : ℂ) ^ (dk 𝕜 * (s - 1 / 2) - dk 𝕜) =
      F x * μ x * (‖x‖ : ℂ) ^ (dk 𝕜 * (s - 1 / 2)) * (‖x‖ ^ (-dk 𝕜) : ℝ) := ae0.mono fun x x0 => by
    rw [sub_eq_add_neg (_ * _), cpow_add _ _ (by simpa using x0), ofReal_cpow (norm_nonneg _), ofReal_neg, mul_assoc (_ * _)]
  refine ⟨.congr ((h.2 _ hs).mono' (m.mul (mp _)) (ae0.mono fun x x0 => ?_)) q, (integral_congr_ae q).symm⟩
  simp only [Pi.mul_apply, norm_mul, u x x0, mul_one, norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 x0)]
  simp
theorem d1_val {x : 𝕜} (h : x ≠ 0) : (d1 x).val = !![x, 0; 0, 1] := Cp.tvF (by simpa [det_fin_two])
theorem diagOne_glOneEntry (g : GL (Fin 1) 𝕜) : d1 (en g) = LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two g := Units.ext (by
  rw [d1_val (glOneEntry_ne_zero g), LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val]; ext i j; rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]; fin_cases i <;> fin_cases j <;> simp [en])
theorem glOneEntry_inv (g : GL (Fin 1) 𝕜) : en g⁻¹ = (en g)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← glOneEntry_mul]; simp [en])
theorem d1_cont : Continuous fun g : GL (Fin 1) 𝕜 => d1 (en g) := by
  have e : ∀ g : GL (Fin 1) 𝕜, (d1 (en g))⁻¹ = d1 (en g⁻¹) := fun g => by simp only [diagOne_glOneEntry, map_inv]
  have c : Continuous fun g : GL (Fin 1) 𝕜 => (d1 (en g)).val := by
    simp only [d1_val (glOneEntry_ne_zero _)]
    exact continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp [continuous_glOneEntry, continuous_const]
  exact Units.continuous_iff.2 ⟨c, by simp only [e]; exact c.comp continuous_inv⟩
theorem antidiagonal_two_val {A : Type} [CommRing A] : (SymplecticTransfer.Jn 2 A).val = !![0, 1; 1, 0] := by
  have := Classical.epsilon_spec (p := fun g : GL (Fin 2) A => ∀ i j, g.val i j = if j = i.rev then 1 else 0)
    ⟨⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [one_fin_two], by simp [one_fin_two]⟩, fun i j => by
      fin_cases i <;> fin_cases j <;> simp [Fin.rev]⟩
  ext i j; rw [SymplecticTransfer.Jn, this]; fin_cases i <;> fin_cases j <;> simp [Fin.rev]
variable {ω : 𝕜ˣ →* ℂˣ} {𝒲 : Set (GL (Fin 2) 𝕜 → ℂ)} {W}
theorem kf1 (L : LocW ω α 𝒲) (h : W ∈ 𝒲) : IsKirillovFunction α fun x => W (d1 x) := ⟨(L.cont W h).comp d1_cont, L.int W h⟩
theorem kf2 (L : LocW ω α 𝒲) (u : ∀ z, ‖(ω z : ℂ)‖ = 1) (h : W ∈ 𝒲) : IsKirillovFunction α fun x => W (SymplecticTransfer.Jn 2 𝕜 * d1 x⁻¹) :=
  ⟨by simp only [← glOneEntry_inv]; exact (L.cont W h).comp (continuous_const.mul (d1_cont.comp continuous_inv)), fun σ hσ =>
    (L.int _ (L.rt W h (SymplecticTransfer.Jn 2 𝕜)) σ hσ).congr (ae0.mono fun x x0 => by
      have : SymplecticTransfer.Jn 2 𝕜 * d1 x⁻¹ = GeneralLinearGroup.scalar _ (Units.mk0 x⁻¹ (inv_ne_zero x0)) * (d1 x * SymplecticTransfer.Jn 2 𝕜) := Units.ext (by
        simp only [Units.val_mul, antidiagonal_two_val, d1_val x0, d1_val (inv_ne_zero x0)]
        ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, x0])
      simp only [this, L.cen W h, norm_mul, u, one_mul, SymplecticTransfer.rightTranslate_apply₂])⟩
end loc
variable {K : Type} [Field K] [NumberField K]
theorem ex_nu (K : Type) [Field K] [NumberField K] (m : MeasurableSpace (ArchimedeanGL₃ K 1)) [@BorelSpace _ _ m] : ∃ ν : @Measure (ArchimedeanGL₃ K 1) m,
    ν.IsHaarMeasure ∧ ∀ (F : RP K → ℝ → ℂ) (F' : CP K → ℂ → ℂ), (∀ w, Integrable fun x => F w x * (‖x‖ ^ (-dk ℝ) : ℝ)) →
      (∀ w, Integrable fun x => F' w x * (‖x‖ ^ (-dk ℂ) : ℝ)) →
      Integrable (fun g : ArchimedeanGL₃ K 1 => (∏ w, F w (en (g.1 w))) * ∏ w, F' w (en (g.2 w))) ν ∧
      ∫ g : ArchimedeanGL₃ K 1, (∏ w, F w (en (g.1 w))) * ∏ w, F' w (en (g.2 w)) ∂ν =
        (∏ w, ∫ x, F w x * (‖x‖ ^ (-dk ℝ) : ℝ)) * ∏ w, ∫ x, F' w x * (‖x‖ ^ (-dk ℂ) : ℝ) := by
  borelize (GL (Fin 1) ℝ) (GL (Fin 1) ℂ)
  have : SecondCountableTopology (GL (Fin 1) ℝ) := isOpenEmbedding_glOneEntry.isInducing.secondCountableTopology
  have : SecondCountableTopology (GL (Fin 1) ℂ) := isOpenEmbedding_glOneEntry.isInducing.secondCountableTopology
  have : LocallyCompactSpace (GL (Fin 1) ℝ) := isOpenEmbedding_glOneEntry.locallyCompactSpace
  have : LocallyCompactSpace (GL (Fin 1) ℂ) := isOpenEmbedding_glOneEntry.locallyCompactSpace
  obtain rfl : m = Prod.instMeasurableSpace := (@BorelSpace.measurable_eq _ _ m _).trans
    (Prod.borelSpace (α := RP K → GL (Fin 1) ℝ) (β := CP K → GL (Fin 1) ℂ)).measurable_eq.symm
  obtain ⟨η, a, b⟩ := ex_eta (𝕜 := ℝ) fun t h => by
    rw [Real.map_volume_mul_left h]; simp [dk, Real.rpow_neg_one, abs_inv]
  obtain ⟨η', a', b'⟩ := ex_eta (𝕜 := ℂ) fun t h => by
    rw [Pc.map_mul_vol h]; simp [dk, ENNReal.ofReal_inv_of_pos (pow_pos (norm_pos_iff.2 h) 2)]
  have := Measure.pi.isHaarMeasure fun _ : RP K => η
  have := Measure.pi.isHaarMeasure fun _ : CP K => η'
  refine ⟨(Measure.pi fun _ => η).prod (Measure.pi fun _ => η'), Measure.prod.instIsHaarMeasure _ _, fun F F' h h' => ⟨?_, ?_⟩⟩
  · exact (Integrable.fintype_prod (f := fun w g => F w (en g)) fun w => (b _).1 (h w)).mul_prod
      (Integrable.fintype_prod (f := fun w g => F' w (en g)) fun w => (b' _).1 (h' w))
  · rw [integral_prod_mul (fun g : RP K → _ => ∏ w, F w (en (g w))) fun g : CP K → _ => ∏ w, F' w (en (g w)),
      integral_fintype_prod_eq_prod (fun w g => F w (en g)), integral_fintype_prod_eq_prod fun w g => F' w (en g)]
    simp only [(b _).2, (b' _).2]
theorem sec_of (ν : Measure (ArchimedeanGL₃ K 1)) [ν.IsHaarMeasure] : IsSec ν := by
  have e : ∀ u : ArchUnipotent K 1, u = 1 := fun u => Subtype.ext (let h := L1.mem_archimedeanUnipotent_iff.1 u.2
    Prod.ext (funext fun w => unitriangular_gl_one_eq_one (h.1 w)) (funext fun w => unitriangular_gl_one_eq_one (h.2 w)))
  have : Unique (ArchUnipotent K 1) := ⟨⟨1⟩, e⟩
  let l : Measure (ArchUnipotent K 1) := Measure.haar
  have l0 : l univ ≠ 0 := (isOpen_univ.measure_pos l univ_nonempty).ne'
  have l1 : l univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  refine ⟨inferInstance, l univ • ν, l, .smul _ l0 l1, inferInstance, fun f _ => ?_⟩
  simp only [e _, OneMemClass.coe_one, one_mul, lintegral_const, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_mul_const' _ _ l1, mul_comm]
def fA (F : RP K → ℝ → ℂ) (F' : CP K → ℂ → ℂ) (g : ArchimedeanGL₃ K 1) : ℂ := (∏ w, F w (en (g.1 w))) * ∏ w, F' w (en (g.2 w))
theorem fI_eq_prod_archimedean_places (F : RP K → ℝ → ℂ) (F' : CP K → ℂ → ℂ) (χ : Hecke K) {μ : RP K → ℝ → ℂ} {μ' : CP K → ℂ → ℂ}
    (h : ∀ w x, (χ.re w x : ℂ) = μ w x) (h' : ∀ w x, (χ.co w x : ℂ) = μ' w x) (s : ℂ) (g : ArchimedeanGL₃ K 1) : fI (fA F F') χ s g =
    (∏ w, F w (en (g.1 w)) * μ w (en (g.1 w)) * (‖en (g.1 w)‖ : ℂ) ^ (dk ℝ * (s - 1 / 2))) *
      ∏ w, F' w (en (g.2 w)) * μ' w (en (g.2 w)) * (‖en (g.2 w)‖ : ℂ) ^ (dk ℂ * (s - 1 / 2)) := by
  have e1 : (χ.χ (adelicDet ((g, 1) : G K 1)) : ℂ) = (∏ w, μ w (en (g.1 w))) * ∏ w, μ' w (en (g.2 w)) := by
    have d : ∀ {𝕜 : Type} [RCLike 𝕜] (x : GL (Fin 1) 𝕜), en x = (GeneralLinearGroup.det x).val := fun x => by simp [en]
    simp only [d, ← h, ← h', Hecke.re, Hecke.co, MonoidHom.comp_apply, ← Units.coe_prod, ← map_prod, ← Units.val_mul, ← map_mul,
      MonoidHom.mulSingle_apply, Finset.univ_prod_mulSingle]
    simp [adelicDet]
  have p : ∀ {𝕜 : Type} [RCLike 𝕜] (x : GL (Fin 1) 𝕜), 0 < ‖en x‖ := fun x =>
    norm_pos_iff.2 (by simpa [det_unique, en] using x.det_ne_zero)
  have e2 : (adI g : ℂ) ^ (s - 1 / 2) = (∏ w, (‖en (g.1 w)‖ : ℂ) ^ (dk ℝ * (s - 1 / 2))) *
      ∏ w, (‖en (g.2 w)‖ : ℂ) ^ (dk ℂ * (s - 1 / 2)) := by
    have a : adI g = (∏ w, ‖en (g.1 w)‖) * ∏ w, ‖en (g.2 w)‖ ^ 2 := by simp [adI, ad, abI, adelicDet, en]
    have b : ∀ {x : ℝ}, 0 < x → ∀ z, (x : ℂ) ^ z = cexp (Real.log x * z) := fun h z => by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 h.ne'), ofReal_log h.le]
    rw [b (show 0 < adI g from ad_pos _), a, Real.log_mul (Finset.prod_pos fun w _ => p _).ne' (Finset.prod_pos fun w _ => pow_pos (p _) _).ne',
      Real.log_prod fun w _ => (p _).ne', Real.log_prod fun w _ => (pow_pos (p _) _).ne']
    simp only [b (p _), ← Complex.exp_sum, ← Complex.exp_add, Real.log_pow, dk]
    congr 1; push_cast; simp [add_mul, Finset.sum_mul, mul_assoc, mul_left_comm]
  rw [fI, e1, e2, fA]; simp only [Finset.prod_mul_distrib]; ring
end BaseChangeAndInduction.GL2ConverseAnalysis
end
end
section
open MeasureTheory Filter Topology Complex Set NumberField Matrix Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.GL2ConverseAnalysis
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction.Cp BaseChangeAndInduction.G
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (La lR QuotientZetaIntegral Cv emb)
theorem mono_mprod {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {I : Type*} (D : Multiset I) {a : I → ℂ → ℂ}
    (h : ∀ i ∈ D, LocalHarmonicAnalysis.Ja.Mono v (a i)) : LocalHarmonicAnalysis.Ja.Mono v fun s => (D.map fun i => a i s).prod := by
  induction D using Multiset.induction_on with
  | empty => exact ⟨1, 0, one_ne_zero, by simp⟩
  | cons i D ih =>
    obtain ⟨c, f, c0, e⟩ := h i (Multiset.mem_cons_self _ _)
    obtain ⟨c', f', c0', e'⟩ := ih fun j m => h j (Multiset.mem_cons_of_mem m)
    exact ⟨c * c', f + f', mul_ne_zero c0 c0', fun s => by
      simp only [] at e' ⊢
      rw [Multiset.map_cons, Multiset.prod_cons, e, e' s]; push_cast
      rw [add_mul, neg_add, cpow_add _ _ LocalHarmonicAnalysis.MirabolicRankinSelberg.qc0]; ring⟩
theorem evq_multiset_prod₂ {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {I : Type*} (D : Multiset I) (P : I → ℂ[X]) (s) :
    evq v (D.map P).prod s = (D.map fun i => evq v (P i) s).prod := by
  simp [evq, eval_multiset_prod]
theorem gammaData_irreducible_product {x : Pt} {ψ} (G : GoodPsi x ψ) {D : Multiset (Cl x)} (h : ∀ a ∈ D, 0 < dm a ∧ IsGenericClass ψ a) (i : IrrM ψ D) {g c : Cl x}
    (e : supp g = D.bind supp) {P Pd : Cl x → ℂ[X]} {ε : Cl x → ℂ → ℂ} (d : ∀ a ∈ D, IsClassRankinSelbergData ψ c a (P a) (Pd a) (ε a)) {Q Qd η} (q : IsClassRankinSelbergData ψ g c Q Qd η) :
    Q = (D.map P).prod ∧ Qd = (D.map Pd).prod ∧ η = fun s => (D.map fun a => ε a s).prod := by
  obtain ⟨⟨g0, w⟩, c0, w'⟩ := q.pos
  have e1 : Q = (D.map P).prod := by
    rw [← lp_eq G q, lp_irr G h i g0 w e c0 w', LpM]
    exact congrArg _ (Multiset.map_congr rfl fun a m => by simpa using lp_eq G ((d a m).symm G))
  have gm : MeromorphicEq (gam g c ψ) fun s => (D.map fun a => gam c a ψ s).prod := by
    refine (gam_supp_left G g0 c0 w w').trans ?_
    rw [e, show D.bind supp = (D.map supp).sum from rfl, multisetGamma_sum_left]
    exact MeromorphicEq.mprod _ fun a m => by
      rw [gam_comm G c0 (h a m).1 w' (h a m).2]; exact (gam_supp_left G (h a m).1 c0 (h a m).2 w').symm
  have m := mono_mprod D fun a m => (d a m).mono G
  have p1 : (D.map Pd).prod.eval 0 = 1 := by
    rw [eval_multiset_prod, Multiset.map_map]; exact Multiset.prod_eq_one fun z m => by
      obtain ⟨a, m', rfl⟩ := Multiset.mem_map.1 m; exact (d a m').one.2
  have k : (fun s => η s * evq x.v (D.map Pd).prod (1 - s)) = fun s => (D.map fun a => ε a s).prod * evq x.v Qd (1 - s) := by
    refine MeromorphicEq.eq_of_cont ?_ ((mono_diff (q.mono G)).continuous.mul ((differentiable_evalQPow _).continuous.comp (by fun_prop)))
      ((mono_diff m).continuous.mul ((differentiable_evalQPow _).continuous.comp (by fun_prop)))
    filter_upwards [gm, (isMeromorphicNowhereLocallyZero_evalQPow q.one.1).ne, ((isMeromorphicNowhereLocallyZero_evalQPow q.one.2).refl 1).ne, ((isMeromorphicNowhereLocallyZero_evalQPow p1).refl 1).ne] with s a b c d'
    rw [q.gam, Multiset.map_congr rfl fun a m => congrFun ((d a m).gam G) s, Multiset.prod_map_div, Multiset.prod_map_mul,
      ← evq_multiset_prod₂, ← evq_multiset_prod₂, ← e1] at a
    · field_simp at a ⊢; exact a
    · exact G
  have k' : ∀ s, η (1 - s) * evq x.v (D.map Pd).prod s = (D.map fun a => ε a (1 - s)).prod * evq x.v Qd s := fun s => by
    simpa using congrFun k (1 - s)
  have l1 := (SupportCharacterSeparation.laurent_mono (q.mono G)).refl
  have l2 := (SupportCharacterSeparation.laurent_mono m).refl
  have e2 : Qd = (D.map Pd).prod := SupportCharacterSeparation.eq_of_dvd (SupportCharacterSeparation.dvd_of (v := x.v) l2 l1 (fun s => (k' s).symm) (fun s _ => (q.mono G).ne _) q.one.2)
    (SupportCharacterSeparation.dvd_of (v := x.v) l1 l2 k' (fun s _ => m.ne _) p1) q.one.2 p1
  exact ⟨e1, e2, MeromorphicEq.eq_of_cont (MeromorphicEq.cancel_right ((isMeromorphicNowhereLocallyZero_evalQPow p1).refl 1) (.of_eq fun s => (congrFun k s).trans (by rw [e2])))
    (mono_diff (q.mono G)).continuous (mono_diff m).continuous⟩
set_option backward.isDefEq.respectTransparency false
variable {k : Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)} {v : AutomorphicTensorProduct.Pl k}
theorem sat_bd' (φ : CD S 2) (hv : v ∉ S) {α : Fin 2 → ℂ} (hα : HeckeM (rho φ v) α) {b : ℝ}
    (hb : ∀ a ∈ φ.D v, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu _ z)) (i) : ‖α⁻¹ i‖ ≤ SymplecticTransfer.qv v ^ b := by
  obtain ⟨g, gen, sp⟩ := LocalWhittakerBounds₃.rho_spec φ hv
  obtain ⟨-, z, q, ea⟩ := hα
  have s1 := BaseChangeAndInduction.CuspFormLocalComponents₂.supp_borel (x := ptV k v) g q
  rw [sp, LocalWhittakerBounds₃.bind_self _ fun a ha => by obtain ⟨z, -, rfl⟩ := hb a ha; exact (BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont z)).supp] at s1
  obtain ⟨z', h1, h2⟩ := hb (ch (nu (ptV k v) (z i))) (by
    rw [s1]; exact Multiset.mem_map.2 ⟨z i, Multiset.mem_map.2 ⟨i, Finset.mem_univ_val _ , rfl⟩, rfl⟩)
  rw [Pi.inv_apply, ea i, LocalWhittakerBounds₃.q_of h2, norm_inv, norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ v), neg_re,
    Real.rpow_neg (SymplecticTransfer.residueCard_pos₃ v).le, inv_inv]
  exact Real.rpow_le_rpow_of_exponent_le (SymplecticTransfer.one_lt_residueCard₇ v).le (abs_le.1 h1).2
theorem charCompDet_mem_whittaker (χ : Hecke k) (ψ) : cg χ v ∈ Wh (χ.cusp.loc v) ψ :=
  (LocalCoefficients.Loc.mem_whittaker_iff_eq_wf (x := ptV k v) ((LocalCoefficients.BaseChangeRankOne.one_loc χ v).iso (LocalCoefficients.BaseChangeRankOne.one_chr _))).2 ⟨1, funext fun g => (one_mul _).symm⟩
theorem tilde_cg_eq_cg_inv (χ : Hecke k) : tilde (cg χ v) = cg (χ.pow (-1)) v := funext fun g => by
  have J : SymplecticTransfer.Jn 1 (AdelicSymplecticBasics.Fv k v) = 1 := unitriangular_gl_one_eq_one fun i j _ => by
    have := Classical.epsilon_spec (p := fun g : GL (Fin 1) (AdelicSymplecticBasics.Fv k v) => ∀ i j, g.val i j = if j = i.rev then 1 else 0)
      ⟨1, fun i j => by fin_cases i; fin_cases j; simp⟩
    rw [SymplecticTransfer.Jn, this]; fin_cases i; fin_cases j; simp
  rw [RankinSelbergTheory.tilde_eq, J, one_mul, cg, cg, Hecke.loc_apply, Hecke.loc_apply, ← Hecke.loc_apply]
  simp only [Hecke.pow, MonoidHom.zpow_apply, _root_.zpow_neg_one, ← Hecke.loc_apply, ← map_inv]
  exact congrArg (fun u => (χ.loc v u : ℂ)) (Units.ext (by simp [SymplecticTransfer.invTranspose]))
theorem weylElement_two_one : partialLongWeylElement₂ 2 1 v = 1 := Units.ext (by
  rw [partialLongWeylElement₂, tvF] <;> [skip; simp [det_fin_two]]
  ext i j; fin_cases i <;> fin_cases j <;> simp)
theorem fj0 {ρ : Rp (GLv (Fin 2) v)} {ψ ψ' W} (h : W ∈ Wh ρ ψ) (W' : GLv (Fin 1) v → ℂ) :
    RankinSelbergTheory.fJ ψ' 0 W W' = fun g => W (emb one_le_two g) * W' g := funext fun g => by simp [RankinSelbergTheory.fJ, RankinSelbergTheory.xI_zero one_le_two h]
theorem sgn_loc (χ : Hecke k) : centralCharacterNegOne (χ.cusp.loc v) = χ.loc v (-1) := by
  have o := LocalCoefficients.BaseChangeRankOne.one_loc χ v
  have := o.nt
  have a : ∀ y, (χ.cusp.loc v).π (GeneralLinearGroup.scalar _ (-1)) y = (χ.loc v (-1) : ℂ) • y := fun y => by
    rw [o.act]; congr 3; ext; simp
  have b : (χ.cusp.loc v).π (GeneralLinearGroup.scalar _ (-1)) = centralCharacterNegOne (χ.cusp.loc v) • 1 := Classical.epsilon_spec
    (p := fun c : ℂ => (χ.cusp.loc v).π (GeneralLinearGroup.scalar _ (-1)) = c • 1) ⟨_, by ext x; simpa using a x⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : (χ.cusp.loc v).Y)
  exact smul_left_injective ℂ hy (by simpa [b] using a y)
def extendByZeroWhittaker (W : UnitaryConverseTheorem.LocalFunctionFamily₃ S 2) (v : AutomorphicTensorProduct.Pl k) : GLv (Fin 2) v → ℂ := if h : v ∈ S then 0 else W ⟨v, h⟩
theorem sides (D : Dat k) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2} (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) {χ : Hecke k} (u : UH χ) (ur : ∀ v ∈ D.S, χ.Unr v) :
    ∃ P Pd ε, D.φ.LE χ.cusp P Pd ε ∧ ∃ e e' : AutomorphicTensorProduct.Pl k → ℂ → ℂ,
      (∀ v ∉ D.S, Differentiable ℂ (e v) ∧ RankinSelbergTheory.Poly (e v) ∧ Differentiable ℂ (e' v) ∧ RankinSelbergTheory.Poly (e' v) ∧
        ∀ s, e' v (1 - s) = χ.loc v (-1) * ((D.φ.D v).map fun a => ε v a s).prod * e v s) ∧
      (∀ᶠ v in cofinite, ∀ s, ((D.φ.D v).map fun a => ε v a s).prod = 1) ∧
      (∀ E, (∀ᶠ s in lR, HasProd (fun v : {v // v ∉ D.S} => ((D.φ.D v).map fun a => evq v.1 (P v a) s).prod⁻¹) (E s)) →
        Side D.S (fun v => ψv v) (extendByZeroWhittaker W) χ (fun v => ((D.φ.D v).map (P v)).prod) e E) ∧
      ∀ E, (∀ᶠ s in lR, HasProd (fun v : {v // v ∉ D.S} => ((D.φ.D v).map fun a => evq v.1 (Pd v a) s).prod⁻¹) (E s)) →
        Side D.S (fun v => (ψv v)⁻¹) (fun v => tilde (extendByZeroWhittaker W v)) (χ.pow (-1)) (fun v => ((D.φ.D v).map (Pd v)).prod) e' E := by
  have G := fun v : AutomorphicTensorProduct.Pl k => CuspFormLocalComponents₂.psi_good v
  have gχ := fun v => (LocalCoefficients.BaseChangeRankOne.one_loc χ v).good (χ.loc_cont v)
  have wχ : ∀ v ψ, Generic (χ.cusp.loc v) ψ := fun v ψ => ⟨_, charCompDet_mem_whittaker χ ψ, fun e => by simpa [cg] using congrFun e 1⟩
  have cχ : ∀ v, 0 < dm (localComponentClass χ.cusp v) ∧ IsGenericClass (ψv v) (localComponentClass χ.cusp v) := fun v =>
    ⟨by rw [CuspFormLocalComponents₂.rank_localComponent]; exact one_pos, (generic_class_iff_generic (gχ v)).2 (wχ v _)⟩
  choose! P Pd ε hP using fun v (a : Cl (ptV k v)) (h : 0 < dm a ∧ IsGenericClass (ψv v) a) => exists_classRankinSelbergData (G v) (cχ v).1 h.1 (cχ v).2 h.2
  have L : ∀ v ∉ D.S, HasPairLAndEpsilonFactors (rho D.φ v) (χ.cusp.loc v) (ψv v) ((D.φ.D v).map (P v)).prod ((D.φ.D v).map (Pd v)).prod
      fun s => ((D.φ.D v).map fun a => ε v a s).prod := fun v h => by
    obtain ⟨g, w, sp⟩ := LocalWhittakerBounds₃.rho_spec D.φ h
    obtain ⟨Q, Qd, η, q⟩ := exists_classRankinSelbergData (G v) (a := cl (rho D.φ v)) (by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]; simp) (cχ v).1 ((generic_class_iff_generic g).2 w) (cχ v).2
    obtain ⟨rfl, rfl, rfl⟩ := gammaData_irreducible_product (G v) (D.φ.gen v h).1 (D.loc v h).1 sp (fun a m => hP v a ((D.φ.gen v h).1 a m)) q
    exact q.any g (gχ v)
  have gw : ∀ v ∉ D.S, RankinSelbergTheory.IsIrreducibleGeneric₂ (rho D.φ v) (ψv v) := fun v h =>
    RankinSelbergTheory.isIrreducibleGeneric_of_generic (LocalWhittakerBounds₃.rho_spec D.φ h).1 (G v).1 (G v).2 (LocalWhittakerBounds₃.rho_spec D.φ h).2.1
  have gw' : ∀ v, RankinSelbergTheory.IsIrreducibleGeneric₂ (χ.cusp.loc v) (ψv v) := fun v => RankinSelbergTheory.isIrreducibleGeneric_of_generic (gχ v) (G v).1 (G v).2 (wχ v _)
  have wh : ∀ v ∉ D.S, extendByZeroWhittaker W v ∈ Wh (rho D.φ v) (ψv v) := fun v h => by
    obtain ⟨Λ, S⟩ := gw v h
    obtain ⟨y, e⟩ := LocalWhittakerBounds₃.wf_of_mem S (hW.1 ⟨v, h⟩)
    rw [extendByZeroWhittaker, dif_neg h, e]; exact ⟨Λ, S.w, y, rfl⟩
  have lt : ∀ v ∉ D.S, LEpsilonFactorsOfLt (rho D.φ v) (χ.cusp.loc v) (ψv v) ((D.φ.D v).map (P v)).prod ((D.φ.D v).map (Pd v)).prod
      fun s => ((D.φ.D v).map fun a => ε v a s).prod := fun v h => by
    rcases L v h with a | a | ⟨a, -⟩
    · exact a.2
    · exact absurd a.1 (by norm_num)
    · exact absurd a (by norm_num)
  choose! e e' q1 q2 q3 using fun v (h : v ∉ D.S) => RankinSelbergTheory.feJ (gw v h) one_lt_two (lt v h) (wh v h) (charCompDet_mem_whittaker χ _)
  have wd : ∀ v ∉ D.S, tilde (extendByZeroWhittaker W v) ∈ Wh (RankinSelbergTheory.tR (rho D.φ v)) (ψv v)⁻¹ := fun v h => (gw v h).tilde.2 ⟨_, wh v h, rfl⟩
  obtain ⟨b, hb⟩ := D.φ.unr
  have gd : ∀ᶠ v in cofinite, ∃ α, SymplecticTransfer.IsCasselmanShalika (ψv v) α (extendByZeroWhittaker W v) ∧ (∀ i, α i ≠ 0 ∧ ‖α i‖ ≤ SymplecticTransfer.qv v ^ max b 0 ∧ ‖α⁻¹ i‖ ≤ SymplecticTransfer.qv v ^ max b 0) ∧
      ((D.φ.D v).map (P v)).prod = RankinSelbergTheory.rankinSelbergEulerPolynomial α (fun _ : Fin 1 => (χ.loc v (SymplecticTransfer.unif v) : ℂ)) ∧
      ((D.φ.D v).map (Pd v)).prod = RankinSelbergTheory.rankinSelbergEulerPolynomial α⁻¹ (fun _ : Fin 1 => (χ.loc v (SymplecticTransfer.unif v) : ℂ))⁻¹ ∧
      ∀ s, ((D.φ.D v).map fun a => ε v a s).prod = 1 := by
    have s : ∀ᶠ v in cofinite, ∀ h : v ∉ D.S, SymplecticTransfer.IsNormalizedSphericalGL (W ⟨v, h⟩) := by
      refine eventually_cofinite.2 (((eventually_cofinite.1 hW.2).image Subtype.val).subset fun v hv => ?_)
      push Not at hv; obtain ⟨h, n⟩ := hv; exact ⟨⟨v, h⟩, n, rfl⟩
    filter_upwards [hb, s, D.S.eventually_cofinite_notMem, RankinSelbergTheory.psi_unr k, LocalCoefficients.BaseChangeRankOne.unr_ae χ] with v a s h c d
    obtain ⟨g, w, -⟩ := LocalWhittakerBounds₃.rho_spec D.φ h
    have s' : SymplecticTransfer.IsNormalizedSphericalGL (extendByZeroWhittaker W v) := by rw [extendByZeroWhittaker, dif_neg h]; exact s h
    have hK : ∀ k₀ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), ∀ g, extendByZeroWhittaker W v (g * k₀) = extendByZeroWhittaker W v g := fun k₀ hk g => congrFun (s'.2 k₀ hk) g
    obtain ⟨Λ, S⟩ := gw v h
    obtain ⟨y, e⟩ := LocalWhittakerBounds₃.wf_of_mem S (Submodule.subset_span (wh v h))
    obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex g ⟨y, fun z => by simpa [e, z, LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf] using s'.1, fun k₀ hk =>
      sub_eq_zero.1 (RankinSelbergTheory.eq_zero_of_whittakerFunctional_eq_zero S fun x => by
        have := hK k₀ hk x
        simp only [e, LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, map_mul, Module.End.mul_apply] at this
        rw [map_sub, map_sub, this, sub_self])⟩
    have a' : ∀ x ∈ D.φ.D v, ∃ z : ℂ, |z.re| ≤ max b 0 ∧ x = ch (nu _ z) := fun x m =>
      (a x m).imp fun z p => ⟨p.1.trans (le_max_left _ _), p.2⟩
    obtain ⟨r1, r2, r3⟩ := RankinSelbergTheory.le_unr two_pos one_pos g (gχ v) hα (((LocalCoefficients.BaseChangeRankOne.one_loc χ v).hecke (χ.loc_cont v) fun _ => (χ.loc v (SymplecticTransfer.unif v) : ℂ)).2 ⟨d, rfl⟩)
      (G v).1 (G v).2 w (wχ v _) (L v h)
    exact ⟨α, RankinSelbergTheory.cs_of_fix ⟨Λ, S⟩ hα c (wh v h) s'.1 hK, fun i => ⟨RankinSelbergTheory.hecke_ne hα i, LocalWhittakerBounds₃.sat_bd _ h hα a' i, sat_bd' _ h hα a' i⟩,
      r1, r2, congrFun (r3 c)⟩
  have li : ∀ v x, (χ.pow (-1)).loc v x = (χ.loc v x)⁻¹ := fun v x => by simp [Hecke.loc_apply, Hecke.pow]
  refine ⟨P, Pd, ε, fun v h a m => ?_, e, e', fun v h => ⟨(RankinSelbergTheory.quot_ent (q1 v h)).1, (RankinSelbergTheory.quot_ent (q1 v h)).2,
    (RankinSelbergTheory.quot_ent (q2 v h)).1, (RankinSelbergTheory.quot_ent (q2 v h)).2, fun s => by simpa [sgn_loc] using q3 v h s⟩,
    gd.mono fun v ⟨_, a⟩ => a.2.2.2.2, fun E hE => ⟨u, ur, fun v h => ⟨(gw v h).cont (wh v h), ?_⟩, fun v h => ⟨?_, ?_⟩,
      ⟨_, le_max_right b 0, gd.mono fun v ⟨α, a⟩ => ⟨α, a.1, fun i => ⟨(a.2.1 i).1, (a.2.1 i).2.1⟩, a.2.2.1⟩⟩, ?_⟩,
    fun E hE => ⟨fun a => by simp [Hecke.pow, u a], fun v h x n => by rw [li, ur v h x n, inv_one],
      fun v h => ⟨(gw v h).contragredient_inv.cont (wd v h), ?_⟩, fun v h => ⟨?_, ?_⟩,
      ⟨_, le_max_right b 0, gd.mono fun v ⟨α, a⟩ => ⟨α⁻¹, RankinSelbergTheory.cs_tilde a.1 fun i => (a.2.1 i).1,
        fun i => ⟨inv_ne_zero (a.2.1 i).1, (a.2.1 i).2.2⟩, by rw [a.2.2.2.1]; congr 1; funext; simp [li]⟩⟩, ?_⟩⟩
  · exact IsClassRankinSelbergData.any (gχ v) (out_good ((D.φ.gen v h).1 a m).1).1 (by rw [LocalHarmonicAnalysis.LinkedSegments.cl_out]; exact hP v a ((D.φ.gen v h).1 a m))
  · have := RankinSelbergTheory.cvJ (χ := ψv v) (j := 0) (gw v h) (gw' v).inv (by norm_num) (wh v h) (charCompDet_mem_whittaker χ _)
    rwa [fj0 (wh v h)] at this
  · exact fun z => by simpa [z] using (lt v h).1.1
  · have := q1 v h
    rw [RankinSelbergTheory.psiJ_eq_zeta_integrand, fj0 (wh v h)] at this; norm_num at this ⊢; exact this
  · exact hE.mono fun s a => a.congr_fun fun v => congrArg Inv.inv (evq_multiset_prod₂ _ _ _)
  · have := RankinSelbergTheory.converges_dual_zetaIntegrand (χ := ψv v) (j := 0) (gw v h) (gw' v).inv (by norm_num) (wh v h) (charCompDet_mem_whittaker χ _) 1
    rwa [SymplecticTransfer.rightTranslate_one₃, fj0 (wd v h), tilde_cg_eq_cg_inv] at this
  · exact fun z => by simpa [z] using (lt v h).2.1.1
  · have := q2 v h
    rw [weylElement_two_one, SymplecticTransfer.rightTranslate_one₃, RankinSelbergTheory.psiJ_eq_zeta_integrand, show 2 - 1 - 1 = 0 from rfl, fj0 (wd v h), tilde_cg_eq_cg_inv] at this; norm_num at this ⊢; exact this
  · exact hE.mono fun s a => a.congr_fun fun v => congrArg Inv.inv (evq_multiset_prod₂ _ _ _)
end BaseChangeAndInduction.GL2ConverseAnalysis
end
end
