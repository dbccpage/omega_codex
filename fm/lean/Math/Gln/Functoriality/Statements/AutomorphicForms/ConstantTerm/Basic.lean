import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.LanglandsConverseDefs
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.SmoothFiniteFunctions
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Admissibility
import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Basic
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.WeightedSeminorms
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.SmoothKFinite
import Gln.Functoriality.Statements.AutomorphicRepresentations.CapelliCasimir
section
open NumberField MeasureTheory Matrix Filter Topology Set
open scoped Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.V.ConstantTermBasic
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.Loc (continuous_expG expG_zero)
open RamanujanSelberg (GK GLFin SmoothAt)
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open IsobaricSumTheory (adelicUnipotent)
open RankinSelbergTheory (G ArchimedeanGL₃ GF ArchimedeanMatrixAlgebra₂ rI uI lc Sm Fix)
open RankinSelbergTheory.A1
variable {K : Type} [Field K] [NumberField K] {n j : ℕ} {f : Fa K n}
theorem uni_c : Continuous (adelicUnipotent : (RamanujanSelberg.Blk n j → AdeleRingProduct K) → G K n) := (IsobaricSumTheory.bas_main K n).2.2.2.2.2.2.2.2.2.2.2.1 j
theorem bd_at (hs : Sm f) (i : ℕ) (g : G K n) (x : ArchimedeanGL₃ K n) :
    ‖iteratedFDeriv ℝ i (lc f g) (rI x)‖ ≤ ‖iteratedFDeriv ℝ i (lc f (g * (x, 1))) 1‖ * ‖rI x⁻¹‖ ^ i := by
  rw [((lc_ev f g x).iteratedFDeriv ℝ i).eq_of_nhds]
  have e : ContinuousLinearMap.mul ℝ _ (rI x⁻¹) (rI x) + 0 = 1 := by simp [matrixRealisation_inv_mul]
  refine (norm_aff isOpen_range_rI (hs _) _ _ (e ▸ one_mem_range_matrixRealisation) i).trans ?_
  rw [e]
  gcongr
  exact ContinuousLinearMap.opNorm_mul_apply_le ..
theorem exists_bound_iteratedFDeriv_on_compact (hs : Sm f) {U : Subgroup (GF K n)} (hU : IsOpen (U : Set (GF K n))) (hf : Fix U f) (i : ℕ)
    {S : Set (G K n)} (hS : IsCompact S) : ∃ B, ∀ g ∈ S, ‖iteratedFDeriv ℝ i (lc f g) 1‖ ≤ B :=
  IsCompact.induction_on (p := fun s => ∃ B, ∀ g ∈ s, ‖iteratedFDeriv ℝ i (lc f g) 1‖ ≤ B) hS ⟨0, by simp⟩
    (fun s t st ⟨B, hB⟩ => ⟨B, fun g hg => hB g (st hg)⟩)
    (fun s t ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨max B B', fun g hg => hg.elim (fun a => (hB g a).trans (le_max_left ..))
      fun a => (hB' g a).trans (le_max_right ..)⟩)
    fun g _ => let ⟨B, hB⟩ := IsobaricSumTheory.CompactConvolutionLie.iteratedFDeriv_localChart_locally_bounded hs hU hf i g; ⟨_, mem_nhdsWithin_of_mem_nhds hB, B, fun _ a => a⟩
theorem mod_loc {U : Subgroup (GF K n)} (hU : IsOpen (U : Set (GF K n))) (hf : Fix U f) (hm : Mod f) (y₀ : G K n) :
    ∃ O ∈ 𝓝 y₀, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ y ∈ O, ∀ h : ArchimedeanGL₃ K n, ‖f (y * (h, 1))‖ ≤ C * ArchimedeanWhittakerTheory.ht h ^ N := by
  obtain ⟨C, N, hC⟩ := hm y₀
  have cp : Continuous fun g : G K n => y₀⁻¹ * g := continuous_const.mul continuous_id
  have o : IsOpen {g : G K n | (y₀⁻¹ * g).2 ∈ U} := hU.preimage (continuous_snd.comp cp)
  have c2 : ContinuousAt (fun g : G K n => ArchimedeanWhittakerTheory.ht (y₀⁻¹ * g).1) y₀ :=
    (ArchimedeanWhittakerTheory.Ker.ht_cont.comp (continuous_fst.comp cp)).continuousAt
  refine ⟨_, inter_mem (o.mem_nhds (show (y₀⁻¹ * y₀).2 ∈ U by simp [U.one_mem]))
    (c2.eventually_lt_const (lt_add_one _)), max C 0 * (ArchimedeanWhittakerTheory.ht (y₀⁻¹ * y₀).1 + 1) ^ N, N, ?_, ?_⟩
  · have := ArchimedeanWhittakerTheory.Ker.ht_pos (y₀⁻¹ * y₀).1
    positivity
  rintro g ⟨hg, hl⟩ h
  have hl : ArchimedeanWhittakerTheory.ht (y₀⁻¹ * g).1 < _ := hl
  have e : g * (h, 1) = y₀ * ((y₀⁻¹ * g).1 * h, 1) * (1, (y₀⁻¹ * g).2) := by
    have a : (((y₀⁻¹ * g).1 * h, 1) : G K n) * (1, (y₀⁻¹ * g).2) = (y₀⁻¹ * g) * (h, 1) := Prod.ext (by simp) (by simp)
    rw [mul_assoc, a, ← mul_assoc, mul_inv_cancel_left]
  rw [e, hf _ hg]
  refine (hC _).trans ?_
  have a := ArchimedeanWhittakerTheory.Ker.ht_mul (y₀⁻¹ * g).1 h
  have p := ArchimedeanWhittakerTheory.Ker.ht_pos h
  have b : ArchimedeanWhittakerTheory.ht ((y₀⁻¹ * g).1 * h) ≤ (ArchimedeanWhittakerTheory.ht (y₀⁻¹ * y₀).1 + 1) * ArchimedeanWhittakerTheory.ht h := a.trans (by gcongr)
  calc C * ArchimedeanWhittakerTheory.ht ((y₀⁻¹ * g).1 * h) ^ N ≤ max C 0 * ArchimedeanWhittakerTheory.ht ((y₀⁻¹ * g).1 * h) ^ N := by
        have := ArchimedeanWhittakerTheory.Ker.ht_pos ((y₀⁻¹ * g).1 * h)
        gcongr
        exact le_max_left ..
    _ ≤ max C 0 * ((ArchimedeanWhittakerTheory.ht (y₀⁻¹ * y₀).1 + 1) * ArchimedeanWhittakerTheory.ht h) ^ N := by
        have := ArchimedeanWhittakerTheory.Ker.ht_pos ((y₀⁻¹ * g).1 * h)
        gcongr
    _ = _ := by rw [mul_pow]; ring
theorem mod_cpt {U : Subgroup (GF K n)} (hU : IsOpen (U : Set (GF K n))) (hf : Fix U f) (hm : Mod f)
    {S : Set (G K n)} (hS : IsCompact S) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ y ∈ S, ∀ h : ArchimedeanGL₃ K n, ‖f (y * (h, 1))‖ ≤ C * ArchimedeanWhittakerTheory.ht h ^ N :=
  IsCompact.induction_on (p := fun s => ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ y ∈ s, ∀ h : ArchimedeanGL₃ K n, ‖f (y * (h, 1))‖ ≤ C * ArchimedeanWhittakerTheory.ht h ^ N)
    hS ⟨0, 0, le_rfl, by simp⟩ (fun s t st ⟨C, N, c, hB⟩ => ⟨C, N, c, fun g hg => hB g (st hg)⟩)
    (fun s t ⟨C, N, c, hB⟩ ⟨C', N', c', hB'⟩ => ⟨C + C', N + N', by positivity, fun g hg h => by
      have p := ArchimedeanWhittakerTheory.Ker.ht_one h
      have a : ArchimedeanWhittakerTheory.ht h ^ N ≤ ArchimedeanWhittakerTheory.ht h ^ (N + N') := pow_le_pow_right₀ p (by omega)
      have b : ArchimedeanWhittakerTheory.ht h ^ N' ≤ ArchimedeanWhittakerTheory.ht h ^ (N + N') := pow_le_pow_right₀ p (by omega)
      have q : 0 ≤ ArchimedeanWhittakerTheory.ht h ^ (N + N') := by positivity
      rw [add_mul]
      rcases hg with x | x
      · nlinarith [hB g x h, mul_le_mul_of_nonneg_left a c, mul_nonneg c' q]
      · nlinarith [hB' g x h, mul_le_mul_of_nonneg_left b c', mul_nonneg c q]⟩)
    fun y _ => let ⟨O, o, C, N, c, h⟩ := mod_loc hU hf hm y; ⟨O, mem_nhdsWithin_of_mem_nhds o, C, N, c, h⟩
section gen
variable {Z : Type} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν] {p : Z → RamanujanSelberg.Blk n j → AdeleRingProduct K}
  {Q : Set (RamanujanSelberg.Blk n j → AdeleRingProduct K)}
def ct (ν : Measure Z) (p : Z → RamanujanSelberg.Blk n j → AdeleRingProduct K) (f : Fa K n) (g : G K n) : ℂ := ∫ z, f (adelicUnipotent (p z) * g) ∂ν
theorem me (mp : @Measurable _ _ _ (borel _) p) {F : (RamanujanSelberg.Blk n j → AdeleRingProduct K) → ℂ} (hF : Continuous F) :
    Measurable fun z => F (p z) := by
  let _ : MeasurableSpace (RamanujanSelberg.Blk n j → AdeleRingProduct K) := borel _
  have : BorelSpace (RamanujanSelberg.Blk n j → AdeleRingProduct K) := ⟨rfl⟩
  exact hF.measurable.comp mp
theorem in_c (mp : @Measurable _ _ _ (borel _) p) (cq : IsCompact Q) (mq : ∀ z, p z ∈ Q)
    {F : (RamanujanSelberg.Blk n j → AdeleRingProduct K) → ℂ} (hF : Continuous F) : Integrable (fun z => F (p z)) ν := by
  obtain ⟨b, hb⟩ := cq.exists_bound_of_continuousOn hF.continuousOn
  exact Integrable.of_bound (me mp hF).aestronglyMeasurable b (.of_forall fun z => hb _ (mq z))
theorem smooth_constantTerm₂ (F : Fin' f) (cf : Continuous f) (mp : @Measurable _ _ _ (borel _) p) (cq : IsCompact Q) (mq : ∀ z, p z ∈ Q) :
    Sm (ct ν p f) := by
  obtain ⟨U, o, fx⟩ := F.lev
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 (isOpen_range_rI (K := K) (n := n)) 1 one_mem_range_matrixRealisation
  have sb : Metric.closedBall (1 : ArchimedeanMatrixAlgebra₂ K n) (r / 2) ⊆ range rI :=
    (Metric.closedBall_subset_ball (by linarith)).trans hr
  have cW : IsCompact (rI ⁻¹' Metric.closedBall (1 : ArchimedeanMatrixAlgebra₂ K n) (r / 2)) :=
    (isEmbedding_rI.isInducing.isCompact_preimage_iff sb).2 (isCompact_closedBall _ _)
  obtain ⟨D, hD⟩ := cW.exists_bound_of_continuousOn (f := fun x : ArchimedeanGL₃ K n => rI x⁻¹)
    (isEmbedding_rI.continuous.comp continuous_inv).continuousOn
  refine smoothFunction_of_contDiffAt_one fun g => ?_
  have cS : IsCompact ((fun q : (RamanujanSelberg.Blk n j → AdeleRingProduct K) × ArchimedeanGL₃ K n => adelicUnipotent q.1 * g * ((q.2, 1) : G K n)) ''
      (Q ×ˢ (rI ⁻¹' Metric.closedBall (1 : ArchimedeanMatrixAlgebra₂ K n) (r / 2)))) :=
    (cq.prod cW).image (((uni_c.comp continuous_fst).mul continuous_const).mul (by fun_prop))
  have sb' : Metric.ball (1 : ArchimedeanMatrixAlgebra₂ K n) (r / 2) ⊆ range rI := Metric.ball_subset_closedBall.trans sb
  have H := smooth_int (ν := ν) (F := fun z => lc f (adelicUnipotent (p z) * g)) (s := Metric.ball (1 : ArchimedeanMatrixAlgebra₂ K n) (r / 2))
    Metric.isOpen_ball (fun z => (F.sm _).mono sb') (fun M hM => ?_) fun i => ?_
  · have e : lc (ct ν p f) g = fun M => ∫ z, lc f (adelicUnipotent (p z) * g) M ∂ν := funext fun M => by
      simp only [lc, ct, mul_assoc]
    rw [e]
    exact at_of Metric.isOpen_ball H.1 (Metric.mem_ball_self (by positivity))
  · obtain ⟨x, rfl⟩ := sb' hM
    simp only [localChart_matrixRealisation]
    exact (me mp (F := fun u => f (adelicUnipotent u * g * ((x, 1) : G K n)))
      (cf.comp ((uni_c.mul continuous_const).mul continuous_const))).aestronglyMeasurable
  · obtain ⟨B, hB⟩ := exists_bound_iteratedFDeriv_on_compact F.sm o fx i cS
    refine ⟨fun _ => max B 0 * D ^ i, integrable_const _, fun z M hM => ?_⟩
    obtain ⟨x, rfl⟩ := sb' hM
    have xW : x ∈ rI ⁻¹' Metric.closedBall (1 : ArchimedeanMatrixAlgebra₂ K n) (r / 2) := Metric.ball_subset_closedBall hM
    refine (bd_at F.sm i _ x).trans (mul_le_mul ((hB _ ⟨(p z, x), ⟨mq z, xW⟩, rfl⟩).trans (le_max_left ..))
      (pow_le_pow_left₀ (norm_nonneg _) (hD x xW) i) (by positivity) (le_max_right ..))
theorem moderate_constantTerm (F : Fin' f) (hm : Mod f) (cq : IsCompact Q) (mq : ∀ z, p z ∈ Q) : Mod (ct ν p f) := fun g => by
  obtain ⟨U, o, fx⟩ := F.lev
  obtain ⟨C, N, C0, h⟩ := mod_cpt o fx hm (cq.image (uni_c.mul continuous_const : Continuous fun u => adelicUnipotent u * g))
  refine ⟨C, N, fun h' => ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun z => f (adelicUnipotent (p z) * (g * (h', 1)))) (C := C * ArchimedeanWhittakerTheory.ht h' ^ N)
    (.of_forall fun z => by
      rw [← mul_assoc]
      exact h _ ⟨_, mq z, rfl⟩ _)
  simpa [ct] using this
theorem constantTerm_lieDeriv {𝕜 : Type} [RCLike 𝕜] {J : GLFin n 𝕜 →* GK K n} (cJ : Continuous J) (sa : SmoothAt J f) (X : Matrix (Fin n) (Fin n) 𝕜)
    (cf : Continuous f) (cd : Continuous (lieDerivativeAlong J X f)) (mp : @Measurable _ _ _ (borel _) p) (cq : IsCompact Q)
    (mq : ∀ z, p z ∈ Q) : ct ν p (lieDerivativeAlong J X f) = lieDerivativeAlong J X (ct ν p f) := funext fun g => by
  have cc : Continuous fun t : ℝ => J (matrixExpGL X t) := cJ.comp (continuous_expG X)
  have cu : ∀ t, Continuous fun u : RamanujanSelberg.Blk n j → AdeleRingProduct K => adelicUnipotent u * (g * J (matrixExpGL X t)) := fun t => uni_c.mul continuous_const
  have cS : IsCompact ((fun q : (RamanujanSelberg.Blk n j → AdeleRingProduct K) × ℝ => adelicUnipotent q.1 * (g * J (matrixExpGL X q.2))) '' (Q ×ˢ Icc (-1) 1)) :=
    (cq.prod isCompact_Icc).image ((uni_c.comp continuous_fst).mul (continuous_const.mul (cc.comp continuous_snd)))
  obtain ⟨b, hb⟩ := cS.exists_bound_of_continuousOn cd.continuousOn
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := fun t z => f (adelicUnipotent (p z) * (g * J (matrixExpGL X t))))
    (F' := fun t z => lieDerivativeAlong J X f (adelicUnipotent (p z) * (g * J (matrixExpGL X t)))) (x₀ := (0 : ℝ)) (s := Icc (-1) 1) (bound := fun _ => b)
    (Icc_mem_nhds (by norm_num) (by norm_num)) (.of_forall fun t => (me mp (cf.comp (cu t))).aestronglyMeasurable)
    (in_c mp cq mq (cf.comp (cu 0))) (me mp (cd.comp (cu 0))).aestronglyMeasurable
    (.of_forall fun z t ht => hb _ ⟨(p z, t), ⟨mq z, ht⟩, rfl⟩) (integrable_const _) (.of_forall fun z t _ => ?_)
  · have e : J (matrixExpGL X 0) = 1 := by rw [expG_zero, map_one]
    have := H.2.deriv
    simp only [e, mul_one] at this
    exact this.symm.trans (congrArg (fun F => deriv F 0) (funext fun t => by simp only [ct]))
  · simpa only [mul_assoc] using ScalarSubquotient.der_t sa X (adelicUnipotent (p z) * g) t
end gen
end AutomorphicRepComparison.V.ConstantTermBasic
end
end
section
open NumberField MeasureTheory Matrix Filter Topology Set
open scoped Classical ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.V
namespace ConstantTermBasic
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SmoothAt capelli elementaryLieDerivative cj)
open SymplecticTransfer (rt)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open IsobaricSumTheory (adelicUnipotent)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open ScalarSubquotient (Ops)
variable {K : Type} [Field K] [NumberField K] {n j : ℕ} {f : Fa K n}
theorem mem_f {φ : Fa K n} : φ ∈ IsobaricSumTheory.SmoothKFiniteSpan K n ↔ Fin' φ := (IsobaricSumTheory.smoothKFinite_statement_holds K n).1 φ
theorem fin_c (F : Fin' f) : Continuous f := ((InducedModule.finC K n).2.2.1 f F).1
theorem finiteVector_rightTranslate_archimedean (F : Fin' f) {k : ArchimedeanGL₃ K n} (h : k ∈ ArchimedeanMaximalCompactGL K n) : Fin' (rt ((k, 1) : GK K n) f) :=
  ((InducedModule.finC K n).2.2.1 f F).2.2.2.1 _ (LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.2 ⟨h, one_mem _⟩)
theorem finiteVector_rightTranslate_finite (F : Fin' f) (h) : Fin' (rt ((1, h) : GK K n) f) := ((InducedModule.finC K n).2.2.1 f F).2.2.2.2.1 h
theorem fin_at (F : Fin' f) : AtI fun _ _ J => ∀ X, Fin' (lieDerivativeAlong J X f) := by
  obtain ⟨a, b⟩ := ((InducedModule.finC K n).2.2.1 f F).2.2.2.2.2
  exact ⟨fun w X => (a w X).1, fun w => ⟨fun X => ((b w).1 X).1, fun X => ((b w).2 X).1⟩⟩
theorem lieDeriv_complexPlace_comp_conj {w : CP K} (X : Matrix (Fin n) (Fin n) ℂ) (φ : Fa K n) :
    lieDerivativeAlong ((jC w).comp (cj n)) X φ = lieDerivativeAlong (jC w) (X.map (starRingEnd ℂ)) φ := funext fun g => by
  simp only [lieDerivativeAlong, MonoidHom.comp_apply, DeterminantTwist₂.conj_expG]
section gen
variable {Z : Type} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν] {p : Z → RamanujanSelberg.Blk n j → AdeleRingProduct K}
  {Q : Set (RamanujanSelberg.Blk n j → AdeleRingProduct K)}
theorem constantTerm_rightTranslate (x : GK K n) (φ : Fa K n) : ct ν p (rt x φ) = rt x (ct ν p φ) := funext fun g => by
  simp only [ct, rt, mul_assoc]
theorem finiteVector_constantTerm (C : Fa K n →ₗ[ℂ] Fa K n) (e : ∀ f, Fin' f → C f = ct ν p f) (F : Fin' f)
    (mp : @Measurable _ _ _ (borel _) p) (cq : IsCompact Q) (mq : ∀ z, p z ∈ Q) : Fin' (ct ν p f) := by
  refine ⟨smooth_constantTerm₂ F (fin_c F) mp cq mq, ?_, ?_⟩
  · obtain ⟨U, o, fx⟩ := F.lev
    refine ⟨U, o, fun u hu g => ?_⟩
    simp only [ct, ← mul_assoc]
    exact integral_congr_ae (.of_forall fun z => fx u hu _)
  · have s : (fun k => rt k (ct ν p f)) '' ((fun k => ((k, 1) : GK K n)) '' ArchimedeanMaximalCompactGL K n) =
        C '' ((fun k => rt k f) '' ((fun k => ((k, 1) : GK K n)) '' ArchimedeanMaximalCompactGL K n)) := by
      simp only [image_image]
      exact image_congr fun k h => by rw [e _ (finiteVector_rightTranslate_archimedean F h), constantTerm_rightTranslate]
    have := F.kf
    unfold IsRightTranslationFinite at this ⊢
    rw [s, ← Submodule.map_span]
    exact Module.Finite.map _ _
theorem constantTerm_commutes_operators (C : Fa K n →ₗ[ℂ] Fa K n) (e : ∀ f, Fin' f → C f = ct ν p f) (F : Fin' f)
    (mp : @Measurable _ _ _ (borel _) p) (cq : IsCompact Q) (mq : ∀ z, p z ∈ Q) : ∀ A ∈ Ops K n, C (A f) = A (C f) := by
  have key : ∀ {𝕜 : Type} [RCLike 𝕜] (J : GLFin n 𝕜 →* GK K n) (X), Continuous J → SmoothAt J f → Fin' (lieDerivativeAlong J X f) →
      C (lieDerivativeAlong J X f) = lieDerivativeAlong J X (C f) := fun J X cJ sa h => by
    rw [e _ h, e _ F, constantTerm_lieDeriv cJ sa X (fin_c F) (fin_c h) mp cq mq]
  obtain ⟨a, b⟩ := fin_at F
  refine (ScalarSubquotient.ops_iff fun A => C (A f) = A (C f)).2 ⟨⟨fun w X => key _ X (LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w) (Cen.smoothAt_jR F.sm w) (a w X),
    fun w => ⟨fun X => key _ X (LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w) (Cen.smoothAt_jC F.sm w) ((b w).1 X), fun X => ?_⟩⟩,
    fun k h => ?_, fun h => ?_⟩
  · simp only [lieDeriv_complexPlace_comp_conj]
    exact key _ _ (LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w) (Cen.smoothAt_jC F.sm w) ((b w).1 _)
  · rw [e _ (finiteVector_rightTranslate_archimedean F h), e _ F, constantTerm_rightTranslate]
  · rw [e _ (finiteVector_rightTranslate_finite F h), e _ F, constantTerm_rightTranslate]
theorem exists_linearMap_constantTerm (mp : @Measurable _ _ _ (borel _) p) (cq : IsCompact Q) (mq : ∀ z, p z ∈ Q) :
    ∃ C : Fa K n →ₗ[ℂ] Fa K n, ∀ f, Fin' f → C f = ct ν p f := by
  have ii : ∀ {φ : Fa K n}, Fin' φ → ∀ g, Integrable (fun z => φ (adelicUnipotent (p z) * g)) ν := fun F g =>
    in_c mp cq mq ((fin_c F).comp (uni_c.mul continuous_const))
  let L : IsobaricSumTheory.SmoothKFiniteSpan K n →ₗ[ℂ] Fa K n :=
    { toFun := fun φ => ct ν p φ.1
      map_add' := fun a b => funext fun g => by
        simp only [ct, Submodule.coe_add, Pi.add_apply]
        exact integral_add (ii (mem_f.1 a.2) g) (ii (mem_f.1 b.2) g)
      map_smul' := fun c a => funext fun g => by
        simp only [ct, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul _ _ }
  obtain ⟨C, hC⟩ := LinearMap.exists_extend L
  exact ⟨C, fun f F => LinearMap.congr_fun hC ⟨f, mem_f.2 F⟩⟩
end gen
section cap
variable {𝕜 : Type} [RCLike 𝕜] {J : GLFin n 𝕜 →* GK K n}
theorem cap_T (T : Fa K n →ₗ[ℂ] Fa K n) (hT : ∀ φ, Fin' φ → Fin' (T φ)) (hl : ∀ φ X, Fin' φ → Fin' (lieDerivativeAlong J X φ))
    (hc : ∀ φ X, Fin' φ → T (lieDerivativeAlong J X φ) = lieDerivativeAlong J X (T φ)) (u : ℂ) {ψ : Fa K n} (F : Fin' ψ) :
    T (capelli J u ψ) = capelli J u (T ψ) := by
  have st : ∀ (σ : Equiv.Perm (Fin n)) (b : Fin n) (φ : Fa K n), RamanujanSelberg.CapelliAlongHomomorphism.op J σ u b φ = elementaryLieDerivative J (σ b) b φ +
      (if σ b = b then u + ((n : ℂ) - 1) / 2 - b.val else 0) • φ := fun σ b φ => funext fun x => by
    simp only [RamanujanSelberg.CapelliAlongHomomorphism.op, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have dF : ∀ φ, Fin' φ → ∀ a b, Fin' (elementaryLieDerivative J a b φ) := fun φ h a b => by
    rw [CapelliCasimir₂.dE_eq_finrank_inv_smul_lieD_sub]
    exact mem_f.1 (Submodule.smul_mem _ _ (Submodule.sub_mem _ (mem_f.2 (hl _ _ h))
      (Submodule.smul_mem _ _ (mem_f.2 (hl _ _ h)))))
  have dT : ∀ φ, Fin' φ → ∀ a b, T (elementaryLieDerivative J a b φ) = elementaryLieDerivative J a b (T φ) := fun φ h a b => by
    simp only [CapelliCasimir₂.dE_eq_finrank_inv_smul_lieD_sub, map_smul, map_sub, hc _ _ h]
  have fold : ∀ (σ : Equiv.Perm (Fin n)) (l : List (Fin n)), Fin' (l.foldr (RamanujanSelberg.CapelliAlongHomomorphism.op J σ u) ψ) ∧
      T (l.foldr (RamanujanSelberg.CapelliAlongHomomorphism.op J σ u) ψ) = l.foldr (RamanujanSelberg.CapelliAlongHomomorphism.op J σ u) (T ψ) := fun σ l => by
    induction l with
    | nil => exact ⟨F, rfl⟩
    | cons b l ih =>
      simp only [List.foldr_cons, st]
      refine ⟨mem_f.1 (Submodule.add_mem _ (mem_f.2 (dF _ ih.1 _ _)) (Submodule.smul_mem _ _ (mem_f.2 ih.1))), ?_⟩
      rw [map_add, map_smul, dT _ ih.1, ih.2]
  have e : ∀ ψ : Fa K n, capelli J u ψ = ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) • (List.finRange n).foldr (RamanujanSelberg.CapelliAlongHomomorphism.op J σ u) ψ :=
    fun ψ => funext fun g => by
      rw [RamanujanSelberg.CapelliAlongHomomorphism.cap_eq, Finset.sum_apply]
      rfl
  rw [e, e, map_sum]
  exact Finset.sum_congr rfl fun σ _ => by rw [map_smul, (fold σ _).2]
theorem cap_in {V : Submodule ℂ (Fa K n)} (d : ∀ ψ ∈ V, ∀ X, lieDerivativeAlong J X ψ ∈ V) (u : ℂ) {ψ : Fa K n} (h : ψ ∈ V) :
    capelli J u ψ ∈ V :=
  CapelliCasimir₂.cap_mem (fun ψ h a b => by
    rw [CapelliCasimir₂.dE_eq_finrank_inv_smul_lieD_sub]
    exact V.smul_mem _ (V.sub_mem (d _ h _) (V.smul_mem _ (d _ h _)))) u h
end cap
end ConstantTermBasic
open ConstantTermBasic in
theorem ctA : CtA := fun K _ _ n => by
  refine ⟨fun j M => ?_, fun V hV hF => ⟨?_, ?_⟩⟩
  · have := M.prob
    let _ := M.ms
    obtain ⟨C, e⟩ := exists_linearMap_constantTerm (ν := M.ν) (p := M.p) M.mp M.cpt M.mem
    exact ⟨C, fun f F => ⟨e f F, by rw [e f F]; exact finiteVector_constantTerm C e F M.mp M.cpt M.mem, fun m => by
      rw [e f F]; exact moderate_constantTerm F m M.cpt M.mem, constantTerm_commutes_operators C e F M.mp M.cpt M.mem⟩⟩
  · rintro f hf ⟨U, fd, hU, ⟨a, b⟩⟩
    refine ⟨U ⊓ V, Submodule.finiteDimensional_of_le inf_le_left, ⟨hU, hf⟩, fun ψ h => hF ψ h.2,
      fun w u ψ h => ⟨a w u ψ h.1, cap_in (fun ψ h X => (hV ψ h).1.1 w X) u h.2⟩,
      fun w => ⟨fun u ψ h => ⟨(b w).1 u ψ h.1, cap_in (fun ψ h X => ((hV ψ h).1.2 w).1 X) u h.2⟩,
        fun u ψ h => ⟨(b w).2 u ψ h.1, cap_in (fun ψ h X => ((hV ψ h).1.2 w).2 X) u h.2⟩⟩⟩
  · rintro T hT f hf ⟨U, fd, hU, hU', a, b⟩
    have hT' : ∀ φ, Fin' φ → Fin' (T φ) := fun φ h => (hT φ h).1
    have st : ∀ {𝕜 : Type} [RCLike 𝕜] {J : RamanujanSelberg.GLFin n 𝕜 →* RamanujanSelberg.GK K n}, (∀ φ X, Fin' φ → Fin' (AutomorphicRepresentationsGL.lieDerivativeAlong J X φ)) →
        (∀ φ X, Fin' φ → T (AutomorphicRepresentationsGL.lieDerivativeAlong J X φ) = AutomorphicRepresentationsGL.lieDerivativeAlong J X (T φ)) → (∀ u, ∀ ψ ∈ U, RamanujanSelberg.capelli J u ψ ∈ U) →
        ∀ u, ∀ ψ ∈ U.map T, RamanujanSelberg.capelli J u ψ ∈ U.map T := fun hl hc c u ψ h => by
      obtain ⟨x, hx, rfl⟩ := h
      rw [← cap_T T hT' hl hc u (hU' x hx)]
      exact Submodule.mem_map_of_mem (c u x hx)
    refine ⟨U.map T, Module.Finite.map _ _, Submodule.mem_map_of_mem hU, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hT' x (hU' x hx)
    · exact ⟨fun w => st (fun φ X h => (fin_at h).1 w X) (fun φ X h => (hT φ h).2 _ (.inl ⟨w, X, rfl⟩)) (a w),
        fun w => ⟨st (fun φ X h => ((fin_at h).2 w).1 X) (fun φ X h => (hT φ h).2 _ (.inr (.inl ⟨w, X, rfl⟩))) (b w).1,
          st (fun φ X h => ((fin_at h).2 w).2 X) (fun φ X h => (hT φ h).2 _ (.inr (.inr (.inl ⟨w, X, rfl⟩)))) (b w).2⟩⟩
end AutomorphicRepComparison.V
end
end
