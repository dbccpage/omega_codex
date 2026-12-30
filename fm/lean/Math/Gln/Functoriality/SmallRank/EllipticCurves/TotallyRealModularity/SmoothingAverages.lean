import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.BumpFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.UniformGrowth
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CasimirOperator
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.StatementComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.CuspFormTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.ClassicalMaassForms
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.RealExistence
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.TwistAndSplitting
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.StatementComparison
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
section
open NumberField MeasureTheory Matrix Complex Set Filter Topology
open NumberField.InfinitePlace.Completion
open scoped Classical ContDiff Matrix.Norms.Operator Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.SmoothingRotationAverages
open AutomorphicRepresentationsGL hiding IsCusp
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open GT (cv AdelicGLTwo₄)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
variable {K : Type} [Field K] [NumberField K]
abbrev IsArchimedeanTestFunction (a : ArchimedeanMatrixAlgebra₂ K 2 → ℂ) : Prop := (glL (RP K) (CP K) 2).Test a
abbrev AngleInterval : Set ℝ := Icc 0 (2 * Real.pi)
def av (c : ℝ → ℂ) (y : ℝ → ArchimedeanGL₃ K 2) (a : ArchimedeanMatrixAlgebra₂ K 2 → ℂ) (M : ArchimedeanMatrixAlgebra₂ K 2) : ℂ :=
  ∫ θ in AngleInterval, c θ * a (rI (y θ)⁻¹ * M)
variable {c : ℝ → ℂ} {y : ℝ → ArchimedeanGL₃ K 2} {a : ArchimedeanMatrixAlgebra₂ K 2 → ℂ}
theorem continuous_rI : Continuous (rI : ArchimedeanGL₃ K 2 → ArchimedeanMatrixAlgebra₂ K 2) := (glL (RP K) (CP K) 2).emb.continuous
theorem average_eq_zero_of_notMem_support (hc : Continuous c) {x : ArchimedeanGL₃ K 2}
    (h : x ∉ (y '' AngleInterval) * tsupport fun x : ArchimedeanGL₃ K 2 => a (rI x)) : av c y a (rI x) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ => ?_
  have : (y θ)⁻¹ * x ∉ tsupport fun x : ArchimedeanGL₃ K 2 => a (rI x) := fun e =>
    h ⟨_, mem_image_of_mem _ hθ, _, e, by simp⟩
  have z := image_eq_zero_of_notMem_tsupport this
  simp only [map_mul] at z
  rw [z, mul_zero]
theorem tst_av_of_continuous (ta : IsArchimedeanTestFunction a) (hc : Continuous c) (hy : Continuous y) : IsArchimedeanTestFunction (av c y a) := by
  refine ⟨contDiff_infty.2 fun n => ?_, ?_⟩
  · exact EisensteinContinuation.M.contDiff_parametric_setIntegral volume isCompact_Icc (z := fun θ => (rI (y θ)⁻¹, c θ))
      ((continuous_rI.comp hy.inv).prodMk hc) n ℂ (fun p : ArchimedeanMatrixAlgebra₂ K 2 × ArchimedeanMatrixAlgebra₂ K 2 × ℂ => p.2.2 * a (p.2.1 * p.1))
      (contDiff_snd.snd.mul ((contDiff_infty.1 ta.1 n).comp (contDiff_snd.fst.mul contDiff_fst)))
  · exact HasCompactSupport.intro ((isCompact_Icc.image hy).mul ta.2) fun x hx => average_eq_zero_of_notMem_support hc hx
theorem cv_av_eq_integral (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] [SFinite ν] (ta : IsArchimedeanTestFunction a) (hc : Continuous c) (hy : Continuous y)
    {φ : AdelicGLTwo₄ K → ℂ} (hφ : Continuous φ) (g : AdelicGLTwo₄ K) :
    cv ν (av c y a) φ g = ∫ θ in AngleInterval, c θ * cv ν a φ (g * (y θ, 1)) := by
  set C : Set (ArchimedeanGL₃ K 2) := (y '' AngleInterval) * tsupport fun x : ArchimedeanGL₃ K 2 => a (rI x) with hC
  have cC : IsCompact C := (isCompact_Icc.image hy).mul ta.2
  have : IsFiniteMeasure (ν.restrict C) := ⟨by simpa using cC.measure_lt_top⟩
  let Fn : ArchimedeanGL₃ K 2 → ℝ → ℂ := fun x θ => c θ * a (rI ((y θ)⁻¹ * x)) * φ (g * (x, 1))
  have cF : Continuous fun p : ArchimedeanGL₃ K 2 × ℝ => Fn p.1 p.2 :=
    ((hc.comp continuous_snd).mul (ta.1.continuous.comp (continuous_rI.comp
      ((hy.comp continuous_snd).inv.mul continuous_fst)))).mul
      ((GT.ConjugationInvariantBump₂.c_pt hφ g).comp continuous_fst)
  have iF : Integrable (Function.uncurry Fn) ((ν.restrict C).prod (volume.restrict AngleInterval)) := by
    rw [Measure.prod_restrict]
    exact cF.continuousOn.integrableOn_compact (cC.prod isCompact_Icc)
  have z1 : ∀ x ∉ C, ∀ θ ∈ AngleInterval, Fn x θ = 0 := fun x hx θ hθ => by
    have : (y θ)⁻¹ * x ∉ tsupport fun x : ArchimedeanGL₃ K 2 => a (rI x) := fun e =>
      hx ⟨_, mem_image_of_mem _ hθ, _, e, by simp⟩
    have z := image_eq_zero_of_notMem_tsupport this
    simp only [Fn]
    rw [z]; simp
  have e1 : ∀ x, av c y a (rI x) * φ (g * (x, 1)) = ∫ θ in AngleInterval, Fn x θ := fun x => by
    simp only [av, Fn, ← map_mul]
    rw [integral_mul_const]
  have e2 : ∀ θ ∈ AngleInterval, c θ * cv ν a φ (g * (y θ, 1)) = ∫ x in C, Fn x θ ∂ν := fun θ hθ => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => z1 x hx θ hθ,
      ← integral_mul_left_eq_self _ (y θ), GT.cv, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have m : g * (y θ, 1) * (x, 1) = g * (y θ * x, 1) := by simp [mul_assoc]
    simp only [Fn, inv_mul_cancel_left, m]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc e2, ← integral_integral_swap iF, GT.cv]
  simp only [← e1]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  rw [average_eq_zero_of_notMem_support hc (by simpa [hC] using hx), zero_mul]
end TotallyRealModularity.SmoothingRotationAverages
namespace TotallyRealModularity.SmoothingRotationAverages
open AutomorphicRepresentationsGL hiding IsCusp
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open GT (cv AdelicGLTwo₄ G2 M2 IsAdelicCuspFormGLTwo IsE jInf)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
variable {K : Type} [Field K] [NumberField K] {a : ArchimedeanMatrixAlgebra₂ K 2 → ℂ} {e : GT.G K ≃ₜ* AdelicGLTwo₄ K}
theorem cuB {φ : AdelicGLTwo₄ K → ℂ} (h : IsAdelicCuspFormGLTwo φ) : RankinSelbergTheory.Cu φ := ⟨⟨h.cont, h.inv⟩, fun g b hb ν E q y => by
  set x : AdelicGLTwo₄ K := y.1 * g
  obtain ⟨c, hc⟩ := h.cen (aI (tG x))
  have e : ∀ u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicUnipotentRadicalGL₂ 2 K (LocalHarmonicAnalysis.CuspFormDecay.wc b), res1 (SymplecticTransfer.rt g φ) (u.1 * y) = c * res1 φ (u.1 * pj x) := fun u => by
    simp only [res1, LinearMap.funLeft_apply, SymplecticTransfer.rt, Subgroup.coe_mul]
    rw [← hc, ← mul_assoc, adelicScalar_comm, mul_assoc _ (scA _), adelicScalar_mul_normOneProj, mul_assoc]
  simp only [e]
  rw [integral_const_mul, h.cusp _ (GT.UniformModerateGrowthExponent.rad_mem b hb) ν E q, mul_zero]⟩
theorem cb_cv_of_ne_zero (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] {φ : AdelicGLTwo₄ K → ℂ} (h : IsAdelicCuspFormGLTwo φ) (ta : IsArchimedeanTestFunction a) (hne : cv ν a φ ≠ 0) :
    IsAdelicCuspFormGLTwo (cv ν a φ) := by
  have hcv : RankinSelbergTheory.Cu (cv ν a φ) := RankinSelbergTheory.S1.isBoundedCuspidal_convolution ν (cuB h) ⟨RankinSelbergTheory.S1.tcc ta, RankinSelbergTheory.S1.tcs ta⟩
  refine ⟨hcv.cont, hcv.inv, fun z => ?_, ?_, ?_, hne⟩
  · obtain ⟨c, hc⟩ := h.cen z
    refine ⟨c, fun g => ?_⟩
    show ∫ x, a (rI x) * φ (scA z * g * (x, 1)) ∂ν = c * ∫ x, a (rI x) * φ (g * (x, 1)) ∂ν
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    rw [mul_assoc, hc]; ring
  · obtain ⟨C, hC⟩ := h.bdd
    have ia : Integrable (fun x : ArchimedeanGL₃ K 2 => ‖a (rI x)‖ * C) ν :=
      ((RankinSelbergTheory.S1.tcc ta).norm.integrable_of_hasCompactSupport (RankinSelbergTheory.S1.tcs ta).norm).mul_const C
    refine ⟨∫ x, ‖a (rI x)‖ * C ∂ν, fun g => norm_integral_le_of_norm_le ia (.of_forall fun x => ?_)⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · intro U hU ν' E q g
    obtain ⟨c, hc, e⟩ := hU
    have e' : U = LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicUnipotentRadicalGL₂ 2 K (LocalHarmonicAnalysis.CuspFormDecay.wc c) := e.trans (GT.UniformModerateGrowthExponent.rad_eq c).symm
    subst e'
    have := hcv.cuspidalTranslate 1 c hc ν' E q g
    have e1 : SymplecticTransfer.rt (1 : AdelicGLTwo₄ K) (cv ν a φ) = cv ν a φ := funext fun g => by simp [SymplecticTransfer.rt]
    rwa [e1] at this
variable (e) in
def ps (ν : Measure (ArchimedeanGL₃ K 2)) (a : ArchimedeanMatrixAlgebra₂ K 2 → ℂ) (φ : GT.G K → ℂ) (g : GT.G K) : ℂ := cv ν a (GT.RealPlaceSelbergFunctional.pb e φ) (e g)
theorem pb_ps_eq_cv_pb (ν : Measure (ArchimedeanGL₃ K 2)) (φ : GT.G K → ℂ) : GT.RealPlaceSelbergFunctional.pb e (ps e ν a φ) = cv ν a (GT.RealPlaceSelbergFunctional.pb e φ) :=
  funext fun g => by simp [GT.RealPlaceSelbergFunctional.pb, ps]
theorem ps_ne {ν : Measure (ArchimedeanGL₃ K 2)} {φ : GT.G K → ℂ} (h : ps e ν a φ ≠ 0) : cv ν a (GT.RealPlaceSelbergFunctional.pb e φ) ≠ 0 := fun z =>
  h (funext fun g => congrFun z (e g))
theorem cont_ps (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] {φ : GT.G K → ℂ} (h : TotallyRealModularity.HasCasimirZero φ) (hE : IsE e) (ta : IsArchimedeanTestFunction a) :
    Continuous (ps e ν a φ) := by
  have hC : IsAdelicCuspFormGLTwo (GT.RealPlaceSelbergFunctional.pb e φ) := GT.isoC GT.isoB K e φ hE h.1
  exact (RankinSelbergTheory.S1.isBoundedCuspidal_convolution ν (cuB hC) ⟨RankinSelbergTheory.S1.tcc ta, RankinSelbergTheory.S1.tcs ta⟩).cont.comp e.continuous
theorem smooth_ps (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] {φ : GT.G K → ℂ} (hφ : Continuous φ) (hE : IsE e) (ta : IsArchimedeanTestFunction a)
    (w : RP K) : GT.SmoothAt (jInf w.1 (ringEquivRealOfIsReal w.2)) (ps e ν a φ) := fun g => by
  have hj := (GT.isoB K e hE).2.2.1 w
  have P := GT.ConjugationInvariantBump₂.plR (K := K) w
  have hs : RankinSelbergTheory.Sm (cv ν a (GT.RealPlaceSelbergFunctional.pb e φ)) := RankinSelbergTheory.S1.smooth_convolution_test ta (hφ.comp e.symm.continuous)
  refine ⟨fun x => RankinSelbergTheory.lc (cv ν a (GT.RealPlaceSelbergFunctional.pb e φ)) (e g) (GT.ConjugationInvariantBump₂.eR w x), (hs (e g)).comp P.cd.contDiffOn fun x hx => ?_,
    fun h => ?_⟩
  · exact ⟨(jR w (GeneralLinearGroup.mkOfDetNeZero (Matrix.of x) hx)).1, P.re _⟩
  · show cv ν a (GT.RealPlaceSelbergFunctional.pb e φ) (e (g * _)) = RankinSelbergTheory.lc (cv ν a (GT.RealPlaceSelbergFunctional.pb e φ)) (e g) (GT.ConjugationInvariantBump₂.eR w h.val)
    rw [← P.re, RankinSelbergTheory.L2.localChart_archimedeanMatrix, ← P.gi, map_mul, hj]
theorem casimir_smoothing_eq_zero (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] {φ : GT.G K → ℂ} (h : TotallyRealModularity.HasCasimirZero φ) (hE : IsE e) (ta : IsArchimedeanTestFunction a) (w : RP K) (g) :
    GT.casimir (GT.lie (jInf w.1 (ringEquivRealOfIsReal w.2))) (ps e ν a φ) g = 0 := by
  have hj := (GT.isoB K e hE).2.2.1 w
  have hc : Continuous (GT.RealPlaceSelbergFunctional.pb e φ) := h.1.cont.comp e.symm.continuous
  have hs : RankinSelbergTheory.Sm (cv ν a (GT.RealPlaceSelbergFunctional.pb e φ)) := RankinSelbergTheory.S1.smooth_convolution_test ta hc
  obtain ⟨ι, _, c, X, Y, hA, hCas, -⟩ := GT.realCasimir_invariantTensor
  obtain ⟨sm, hl⟩ := h.2.2 w.1 w.2
  obtain ⟨s2, ev⟩ := GT.ConjugationInvariantBump₂.inheritsInvariantEigenvalues_cv (GT.ConjugationInvariantBump₂.plR w) ν hc ta hs ι c X Y 0 hA (GT.RealPlaceSelbergFunctional.contDiffTwoAlong_pullback hj sm) (fun g => by
    rw [← hCas, GT.RealPlaceSelbergFunctional.casimir_pullback (GT.RealPlaceSelbergFunctional.lie_pullback hj), hl]; simp)
  have := GT.RealPlaceSelbergFunctional.casimir_pullback (GT.RealPlaceSelbergFunctional.lie_pullback hj) (ps e ν a φ) (e g)
  rw [pb_ps_eq_cv_pb, hCas, ev, e.symm_apply_apply] at this
  simpa using this.symm
end TotallyRealModularity.SmoothingRotationAverages
end
end
section
open NumberField MeasureTheory Matrix Complex Set Filter Topology
open NumberField.InfinitePlace.Completion
open scoped Classical ContDiff Matrix.Norms.Operator Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.SmoothingRotationAverages
open AutomorphicRepresentationsGL hiding IsCusp
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open GT (cv AdelicGLTwo₄ G2 M2 IsAdelicCuspFormGLTwo IsE jInf)
variable {K : Type} [Field K] [NumberField K] {a : ArchimedeanMatrixAlgebra₂ K 2 → ℂ} {e : GT.G K ≃ₜ* AdelicGLTwo₄ K}
abbrev RotationMatrix (θ : ℝ) : G2 ℝ := GT.ex !![0, 1; -1, 0] θ
theorem rotationMatrix_eq_rot (θ : ℝ) : RotationMatrix θ = AutomorphicRepresentationsGL.CM.rot θ := rfl
theorem rotationMatrix_add (s t : ℝ) : RotationMatrix (s + t) = RotationMatrix s * RotationMatrix t := AutomorphicRepresentationsGL.Loc.expG_add _ s t
theorem continuous_Rt : Continuous RotationMatrix := AutomorphicRepresentationsGL.Loc.continuous_expG _
theorem Rt_val_eq_rotation_matrix (t : ℝ) : (RotationMatrix t).val = !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] := AutomorphicRepresentationsGL.CM.exp_W t
theorem Rt_two_pi : RotationMatrix (2 * Real.pi) = 1 := Units.ext (by rw [Rt_val_eq_rotation_matrix]; ext i j; fin_cases i <;> fin_cases j <;> simp)
theorem Rt_pi_eq_neg_one : RotationMatrix Real.pi = -1 := Units.ext (by rw [Rt_val_eq_rotation_matrix]; ext i j; fin_cases i <;> fin_cases j <;> simp)
abbrev jw (w : RP K) : G2 ℝ →* GT.G K := jInf w.1 (ringEquivRealOfIsReal w.2)
def yy (w : RP K) (z : ℝ → G2 ℝ) (θ : ℝ) : ArchimedeanGL₃ K 2 := (jR w (z θ)).1
theorem map_jw_eq_jR (hE : IsE e) (w : RP K) (h : G2 ℝ) : e (jw w h) = jR w h := (GT.isoB K e hE).2.2.1 w h
theorem continuous_yy₂ (w : RP K) {z : ℝ → G2 ℝ} (hz : Continuous z) : Continuous (yy (K := K) w z) :=
  continuous_fst.comp ((GT.ConjugationInvariantBump₂.plR (K := K) w).cont.comp hz)
theorem yy_prod_one (hE : IsE e) (w : RP K) (z : ℝ → G2 ℝ) (θ : ℝ) : ((yy (K := K) w z θ, 1) : AdelicGLTwo₄ K) = e (jw w (z θ)) := by
  rw [map_jw_eq_jR hE]; exact ((GT.ConjugationInvariantBump₂.plR (K := K) w).gi _).symm
theorem smoothing_average_eq_integral (hE : IsE e) (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] [SFinite ν] (ta : IsArchimedeanTestFunction a) {c : ℝ → ℂ} (hc : Continuous c)
    (w : RP K) {z : ℝ → G2 ℝ} (hz : Continuous z) {φ : GT.G K → ℂ} (hφ : Continuous φ) (g : GT.G K) :
    ps e ν (av c (yy w z) a) φ g = ∫ θ in AngleInterval, c θ * ps e ν a φ (g * jw w (z θ)) := by
  simp only [ps, map_mul]
  have h2 : Continuous (GT.RealPlaceSelbergFunctional.pb e φ) := hφ.comp e.symm.continuous
  rw [cv_av_eq_integral ν ta hc (continuous_yy₂ w hz) h2]
  simp only [yy_prod_one hE]
theorem jR_commute_of_ne {w w' : RP K} (h : w ≠ w') (a b : G2 ℝ) :
    jR (ι := Fin 2) w a * jR w' b = jR w' b * jR w a := by
  refine Prod.ext (Prod.ext (funext fun u => ?_) ?_) ?_
  · by_cases e1 : u = w
    · subst e1; simp [jR, Pi.mulSingle_eq_of_ne h]
    · simp [jR, Pi.mulSingle_eq_of_ne e1]
  · simp [jR]
  · simp [jR]
theorem jw_mul_comm_of_ne (hE : IsE e) {w w' : RP K} (h : w ≠ w') (a b : G2 ℝ) : jw w a * jw w' b = jw w' b * jw w a :=
  e.injective (by simp only [map_mul, map_jw_eq_jR hE, jR_commute_of_ne h])
theorem weight_smoothing_average (hE : IsE e) (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] [SFinite ν] (ta : IsArchimedeanTestFunction a) {c : ℝ → ℂ} (hc : Continuous c)
    {w w' : RP K} (hw : w ≠ w') {z : ℝ → G2 ℝ} (hz : Continuous z) {φ : GT.G K → ℂ} (hφ : Continuous φ) (k : G2 ℝ) (s : ℂ)
    (h : ∀ g, ps e ν a φ (g * jw w' k) = s * ps e ν a φ g) (g : GT.G K) :
    ps e ν (av c (yy w z) a) φ (g * jw w' k) = s * ps e ν (av c (yy w z) a) φ g := by
  rw [smoothing_average_eq_integral hE ν ta hc w hz hφ, smoothing_average_eq_integral hE ν ta hc w hz hφ, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun θ => ?_)
  show c θ * ps e ν a φ (g * jw w' k * jw w (z θ)) = s * (c θ * ps e ν a φ (g * jw w (z θ)))
  rw [mul_assoc g, ← jw_mul_comm_of_ne hE hw, ← mul_assoc, h]
  ring
def ch (m : ℤ) (θ : ℝ) : ℂ := exp (-(m * θ * I))
theorem continuous_angleCharacter (m : ℤ) : Continuous (ch m) := by unfold ch; fun_prop
theorem periodic_angleCharacter (m : ℤ) : Function.Periodic (ch m) (2 * Real.pi) := fun θ => by
  have : -((m : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * I) = -(m * θ * I) + (-m : ℤ) * (2 * Real.pi * I) := by
    push_cast; ring
  rw [ch, this, exp_add, exp_int_mul_two_pi_mul_I, mul_one]; rfl
theorem integral_angleInterval_eq (f : ℝ → ℂ) : ∫ θ in AngleInterval, f θ = ∫ θ in (0 : ℝ)..2 * Real.pi, f θ := by
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Icc_eq_integral_Ioc]
theorem wt_same (hE : IsE e) (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] [SFinite ν] (ta : IsArchimedeanTestFunction a) (m : ℤ) (w : RP K) (h : G2 ℝ)
    {φ : GT.G K → ℂ} (hφ : Continuous φ) (hu : Continuous (ps e ν a φ)) (t : ℝ) (g : GT.G K) :
    ps e ν (av (ch m) (yy w fun θ => RotationMatrix θ * h) a) φ (g * jw w (RotationMatrix t)) =
      exp (m * t * I) * ps e ν (av (ch m) (yy w fun θ => RotationMatrix θ * h) a) φ g := by
  have hz : Continuous fun θ => RotationMatrix θ * h := continuous_Rt.mul continuous_const
  rw [smoothing_average_eq_integral hE ν ta (continuous_angleCharacter m) w hz hφ, smoothing_average_eq_integral hE ν ta (continuous_angleCharacter m) w hz hφ, integral_angleInterval_eq, integral_angleInterval_eq]
  set F : ℝ → ℂ := fun θ => ch m θ * ps e ν a φ (g * jw w (RotationMatrix θ * h)) with hF
  have per : Function.Periodic F (2 * Real.pi) := fun θ => by
    simp only [hF, rotationMatrix_add, Rt_two_pi, mul_one, periodic_angleCharacter m θ]
  have e1 : ∀ θ : ℝ, ch m θ * ps e ν a φ (g * jw w (RotationMatrix t) * jw w (RotationMatrix θ * h)) = exp (m * t * I) * F (θ + t) := fun θ => by
    have : RotationMatrix (θ + t) = RotationMatrix t * RotationMatrix θ := by rw [add_comm, rotationMatrix_add]
    simp only [hF, this, mul_assoc, map_mul, ch]
    rw [← mul_assoc (exp _), ← exp_add]
    congr 2
    push_cast; ring
  simp only [e1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right F t]
  have := per.intervalIntegral_add_eq (0 + t) 0
  rw [zero_add, zero_add] at this
  rw [zero_add, add_comm _ t, this]
end TotallyRealModularity.SmoothingRotationAverages
namespace TotallyRealModularity.SmoothingRotationAverages
open AutomorphicRepresentationsGL hiding IsCusp
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open GT (cv AdelicGLTwo₄ G2 M2 IsAdelicCuspFormGLTwo IsE jInf)
variable {K : Type} [Field K] [NumberField K] {a : ArchimedeanMatrixAlgebra₂ K 2 → ℂ} {e : GT.G K ≃ₜ* AdelicGLTwo₄ K}
theorem keep_ps (hE : IsE e) (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] (ta : IsArchimedeanTestFunction a) {φ : GT.G K → ℂ} (hφ : Continuous φ) :
    TotallyRealModularity.Keep φ (ps e ν a φ) := by
  intro ι _ c k h g
  have h2 : Continuous (GT.RealPlaceSelbergFunctional.pb e φ) := hφ.comp e.symm.continuous
  have E : ∀ i x, a (rI x) * GT.RealPlaceSelbergFunctional.pb e φ (e (g * TotallyRealEllipticStatement.jAf (k i)) * (x, 1)) =
      a (rI x) * φ (e.symm (e g * (x, 1)) * TotallyRealEllipticStatement.jAf (k i)) := fun i x => by
    have m : e g * e (TotallyRealEllipticStatement.jAf (k i)) * ((x, 1) : AdelicGLTwo₄ K) = e g * (x, 1) * e (TotallyRealEllipticStatement.jAf (k i)) := by
      have q : e (TotallyRealEllipticStatement.jAf (k i)) = (1, k i) := GT.ModerateCuspFormSmoothing.e_jAf hE (k i)
      rw [q]; simp [mul_assoc]
    simp only [GT.RealPlaceSelbergFunctional.pb, map_mul, m, e.symm_apply_apply]
  simp only [ps, cv, E]
  have : ∀ i, Integrable (fun x : ArchimedeanGL₃ K 2 => c i * (a (rI x) * φ (e.symm (e g * (x, 1)) * TotallyRealEllipticStatement.jAf (k i)))) ν := fun i => by
    have := (GT.ConjugationInvariantBump₂.integrable_convolution_integrand₆ ν ta h2 (e (g * TotallyRealEllipticStatement.jAf (k i)))).const_mul (c i)
    simpa only [E] using this
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => this i]
  have z : ∀ x : ArchimedeanGL₃ K 2, ∑ i, c i * (a (rI x) * φ (e.symm (e g * (x, 1)) * TotallyRealEllipticStatement.jAf (k i))) = 0 := fun x => by
    have := h (e.symm (e g * (x, 1)))
    calc _ = a (rI x) * ∑ i, c i * φ (e.symm (e g * (x, 1)) * TotallyRealEllipticStatement.jAf (k i)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [this, mul_zero]
  simp only [z, integral_zero]
theorem hasCasimirZero_ps (hE : IsE e) (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] {φ : GT.G K → ℂ} (h : TotallyRealModularity.HasCasimirZero φ) (ta : IsArchimedeanTestFunction a)
    (hne : ps e ν a φ ≠ 0) : TotallyRealModularity.HasCasimirZero (ps e ν a φ) := by
  refine ⟨GT.isoD GT.isoB GT.sanDom K e _ hE (cb_cv_of_ne_zero ν (GT.isoC GT.isoB K e φ hE h.1) ta (ps_ne hne)), fun z g => ?_,
    fun w hw => ⟨smooth_ps ν h.1.cont hE ta ⟨w, hw⟩, casimir_smoothing_eq_zero ν h hE ta ⟨w, hw⟩⟩⟩
  refine integral_congr_ae (.of_forall fun x => ?_)
  have : e.symm (e (GT.diag z z * g) * (x, 1)) = GT.diag z z * e.symm (e g * (x, 1)) := by simp [map_mul, mul_assoc]
  show a (rI x) * φ (e.symm (e (GT.diag z z * g) * (x, 1))) = a (rI x) * φ (e.symm (e g * (x, 1)))
  rw [this, h.2.1]
theorem exists_jR_neg_one_eq_scalar (w : RP K) : ∃ z : IdeleGroup₃ K, jR w (-1 : G2 ℝ) = scA z := by
  refine ⟨((Pi.mulSingle w (-1), 1), 1), Prod.ext (Prod.ext ?_ ?_) ?_⟩
  · funext u
    by_cases h : u = w
    · subst h; ext a b; fin_cases a <;> fin_cases b <;> simp [jR, scA]
    · simp [jR, scA, Pi.mulSingle_eq_of_ne h]
  · funext u; simp [jR, scA]
  · simp [jR, scA]
theorem mul_jR_neg_one_comm (w : RP K) (g : AdelicGLTwo₄ K) : g * jR w (-1 : G2 ℝ) = jR w (-1 : G2 ℝ) * g := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext u
    by_cases h : u = w
    · subst h; simp [jR]
    · simp [jR, Pi.mulSingle_eq_of_ne h]
  · funext u; simp [jR]
  · simp [jR]
theorem even_m (hE : IsE e) {u : GT.G K → ℂ} (h : TotallyRealModularity.HasCasimirZero u) (w : RP K) (m : ℤ)
    (hw : ∀ (t : ℝ) g, u (g * jw w (RotationMatrix t)) = exp (m * t * I) * u g) : Even m := by
  obtain ⟨g₀, hg⟩ : ∃ g, u g ≠ 0 := Function.ne_iff.1 h.1.ne
  obtain ⟨z, hz⟩ := exists_jR_neg_one_eq_scalar w
  obtain ⟨z', hz'⟩ := (GT.isoB K e hE).2.2.2.2 z
  have c : g₀ * jw w (-1) = GT.diag z' z' * g₀ := e.injective (by rw [map_mul, map_mul, map_jw_eq_jR hE, mul_jR_neg_one_comm, hz, hz'])
  have := hw Real.pi g₀
  rw [Rt_pi_eq_neg_one, c, h.2.1] at this
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (mul_right_cancel₀ hg ((one_mul _).trans this)).symm
  have pi : (Real.pi : ℂ) * I ≠ 0 := by simp
  have : (m : ℂ) = ((n + n : ℤ) : ℂ) := by
    apply mul_right_cancel₀ pi
    push_cast
    linear_combination hn
  exact ⟨n, by exact_mod_cast this⟩
theorem two_le [IsTotallyReal K] (hM : GT.Main) {u : GT.G K → ℂ} (h : TotallyRealModularity.HasCasimirZero u) (w : RP K) (m : ℤ)
    (hw : ∀ (t : ℝ) g, u (g * jw w (RotationMatrix t)) = exp (m * t * I) * u g) : 2 ≤ |m| := by
  obtain ⟨sm, hc⟩ := h.2.2 w.1 w.2
  rcases (hM K (Or.inl inferInstance)).2.2.1 u w.1 w.2 m 0 h.1 sm hw (fun g => by rw [hc, zero_mul]) with ⟨x, h1, h2⟩ | ⟨k, h1, h2, -⟩
  · have : x = 0 := by exact_mod_cast h2.symm
    linarith
  · exact h1.trans h2
theorem lie_pull {H : Type} [Group H] (j : G2 ℝ →* H) (g : H) (X : M2 ℝ) (ψ : H → ℂ) :
    GT.lie (MonoidHom.id _) X (fun h => ψ (g * j h)) = fun h => GT.lie j X ψ (g * j h) := by
  funext h
  simp only [GT.lie, MonoidHom.id_apply, map_mul, mul_assoc]
end TotallyRealModularity.SmoothingRotationAverages
end
end
section
open NumberField MeasureTheory Matrix Complex Set Filter Topology
open NumberField.InfinitePlace.Completion
open scoped Classical ContDiff Matrix.Norms.Operator Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.SmoothingRotationAverages
open AutomorphicRepresentationsGL hiding IsCusp
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open GT (cv AdelicGLTwo₄ G2 M2 IsAdelicCuspFormGLTwo IsE jInf)
variable {K : Type} [Field K] [NumberField K] {a : ArchimedeanMatrixAlgebra₂ K 2 → ℂ} {e : GT.G K ≃ₜ* AdelicGLTwo₄ K}
theorem four (hE : IsE e) (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] [SFinite ν] (ta : IsArchimedeanTestFunction a) (w : RP K) {φ : GT.G K → ℂ}
    (hφ : Continuous φ) (hu : Continuous (ps e ν a φ)) {g₀ : GT.G K} (hg : ps e ν a φ g₀ ≠ 0) :
    ∃ m : ℤ, ps e ν (av (ch m) (yy w fun θ => RotationMatrix θ * 1) a) φ g₀ ≠ 0 := by
  by_contra hn
  set ψ : ℝ → ℂ := fun θ => ps e ν a φ (g₀ * jw w (RotationMatrix θ)) with hψ
  have cj : Continuous (jw (K := K) w) := by
    have : (jw (K := K) w : G2 ℝ → GT.G K) = e.symm ∘ jR w := funext fun h => by simp [← map_jw_eq_jR hE]
    rw [this]
    exact e.symm.continuous.comp (GT.ConjugationInvariantBump₂.plR (K := K) w).cont
  have c : Continuous ψ := hu.comp (continuous_const.mul (cj.comp continuous_Rt))
  have p : Function.Periodic ψ (2 * Real.pi) := fun θ => by simp only [hψ, rotationMatrix_add, Rt_two_pi, mul_one]
  have z : ∀ m ∉ (∅ : Finset ℤ), LocalHarmonicAnalysis.Lr.D.CircleFourierIntegral m ψ = 0 := fun m _ => by
    have hz : Continuous fun θ => RotationMatrix θ * (1 : G2 ℝ) := continuous_Rt.mul continuous_const
    have := not_not.1 (not_exists.1 hn m)
    rw [smoothing_average_eq_integral hE ν ta (continuous_angleCharacter m) w hz hφ, integral_angleInterval_eq] at this
    rw [LocalHarmonicAnalysis.Lr.D.CircleFourierIntegral, ← this]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hψ, ch, mul_one, mul_comm]
  have := LocalHarmonicAnalysis.Lr.D.eq_sum_FI_mul_E c p ∅ z 0
  simp only [hψ, Finset.sum_empty] at this
  apply hg
  have r : RotationMatrix 0 = 1 := Units.ext (by rw [Rt_val_eq_rotation_matrix]; ext i j; fin_cases i <;> fin_cases j <;> simp)
  simpa [r] using this
theorem step [IsTotallyReal K] (hM : GT.Main) (hL : TotallyRealModularity.Low) (hE : IsE e) (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] [SFinite ν]
    {φ : GT.G K → ℂ} (h : TotallyRealModularity.HasCasimirZero φ) (ta : IsArchimedeanTestFunction a) (hne : ps e ν a φ ≠ 0) (w : RP K) :
    ∃ a' : ArchimedeanMatrixAlgebra₂ K 2 → ℂ, IsArchimedeanTestFunction a' ∧ ps e ν a' φ ≠ 0 ∧ (∀ (t : ℝ) g, ps e ν a' φ (g * jw w (RotationMatrix t)) = exp (2 * t * I) * ps e ν a' φ g) ∧
      ∀ w', w ≠ w' → ∀ k s, (∀ g, ps e ν a φ (g * jw w' k) = s * ps e ν a φ g) →
        ∀ g, ps e ν a' φ (g * jw w' k) = s * ps e ν a' φ g := by
  have hφ := h.1.cont
  have hu := cont_ps ν h hE ta
  obtain ⟨g₀, hg⟩ : ∃ g, ps e ν a φ g ≠ 0 := Function.ne_iff.1 hne
  obtain ⟨m, hm⟩ := four hE ν ta w hφ hu hg
  have hz (x : G2 ℝ) : Continuous fun θ => RotationMatrix θ * x := continuous_Rt.mul continuous_const
  set a₁ := av (ch m) (yy w fun θ => RotationMatrix θ * 1) a with ha₁
  have t₁ : IsArchimedeanTestFunction a₁ := tst_av_of_continuous ta (continuous_angleCharacter m) (continuous_yy₂ w (hz 1))
  have n₁ : ps e ν a₁ φ ≠ 0 := fun z => hm (congrFun z g₀)
  have C₁ := hasCasimirZero_ps hE ν h t₁ n₁
  have u₁ := cont_ps ν h hE t₁
  have w₁ := wt_same hE ν ta m w 1 hφ hu
  obtain ⟨sm, hc⟩ := C₁.2.2 w.1 w.2
  obtain ⟨g₁, hg₁⟩ : ∃ g, ps e ν a₁ φ g ≠ 0 := Function.ne_iff.1 n₁
  set f : G2 ℝ → ℂ := fun x => ps e ν a₁ φ (g₁ * jw w x) with hf
  have f0 : f ≠ 0 := fun z => hg₁ (by simpa [hf] using congrFun z 1)
  obtain ⟨x, y, hxy⟩ := hL f m (fun g => by
      obtain ⟨Φ, c1, c2⟩ := sm (g₁ * jw w g)
      exact ⟨Φ, c1, fun k => by simpa [hf, mul_assoc] using c2 k⟩) f0 (two_le hM C₁ w m w₁) (even_m hE C₁ w m w₁)
    (fun θ g => by
      show ps e ν a₁ φ (g₁ * jw w (g * RotationMatrix θ)) = _ * ps e ν a₁ φ (g₁ * jw w g)
      rw [map_mul, ← mul_assoc]
      exact w₁ θ _) (fun g => by
      have := hc (g₁ * jw w g)
      simp only [GT.casimir, lie_pull (jw w) g₁, hf] at this ⊢
      exact this)
  set a₂ := av (ch 2) (yy w fun θ => RotationMatrix θ * y) a₁ with ha₂
  refine ⟨a₂, tst_av_of_continuous t₁ (continuous_angleCharacter 2) (continuous_yy₂ w (hz y)), fun z => hxy ?_, fun t g => ?_, fun w' hw k s hk g => ?_⟩
  · have := congrFun z (g₁ * jw w x)
    rw [smoothing_average_eq_integral hE ν t₁ (continuous_angleCharacter 2) w (hz y) hφ, integral_angleInterval_eq] at this
    refine Eq.trans (intervalIntegral.integral_congr fun θ _ => ?_) this
    simp [hf, ch, mul_assoc]
  · simpa using wt_same hE ν t₁ 2 w y hφ u₁ t g
  · exact weight_smoothing_average hE ν t₁ (continuous_angleCharacter 2) hw (hz y) hφ k s (weight_smoothing_average hE ν ta (continuous_angleCharacter m) hw (hz 1) hφ k s hk) g
theorem all [IsTotallyReal K] (hM : GT.Main) (hL : TotallyRealModularity.Low) (hE : IsE e) (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] [SFinite ν]
    {φ : GT.G K → ℂ} (h : TotallyRealModularity.HasCasimirZero φ) (ta : IsArchimedeanTestFunction a) (hne : ps e ν a φ ≠ 0) (S : Finset (RP K)) :
    ∃ a' : ArchimedeanMatrixAlgebra₂ K 2 → ℂ, IsArchimedeanTestFunction a' ∧ ps e ν a' φ ≠ 0 ∧
      ∀ w ∈ S, ∀ (t : ℝ) g, ps e ν a' φ (g * jw w (RotationMatrix t)) = exp (2 * t * I) * ps e ν a' φ g := by
  induction S using Finset.induction_on with
  | empty => exact ⟨a, ta, hne, by simp⟩
  | insert w S hw ih =>
    obtain ⟨a₁, t₁, n₁, h₁⟩ := ih
    obtain ⟨a₂, t₂, n₂, h₂, h₃⟩ := step hM hL hE ν h t₁ n₁ w
    refine ⟨a₂, t₂, n₂, fun w' hw' t g => ?_⟩
    rcases Finset.mem_insert.1 hw' with rfl | hS
    · exact h₂ t g
    · exact h₃ w' (fun e => hw (e ▸ hS)) _ _ (h₁ w' hS t) g
end TotallyRealModularity.SmoothingRotationAverages
namespace TotallyRealModularity
open SmoothingRotationAverages
theorem toWeightTwoOfLowering_holds : ToWeightTwoOfLowering := fun hM hL F _ _ _ φ h => by
  obtain ⟨e, hE⟩ := GT.isoA F
  have h0 : GT.RealPlaceSelbergFunctional.pb e φ ≠ 0 := fun z => h.1.ne (funext fun g => by simpa [GT.RealPlaceSelbergFunctional.pb] using congrFun z (e g))
  obtain ⟨ν, a, hν, ta, hc, -⟩ := GT.bump F (GT.RealPlaceSelbergFunctional.pb e φ) (h.1.cont.comp e.symm.continuous) h0
  have := hν
  have hne : ps e ν a φ ≠ 0 := fun z => hc (funext fun g => by simpa [ps] using congrFun z (e.symm g))
  obtain ⟨a', t', n', hw⟩ := all hM hL hE ν h ta hne Finset.univ
  have C := hasCasimirZero_ps hE ν h t' n'
  exact ⟨ps e ν a' φ, C, keep_ps hE ν t' h.1.cont, fun w hw' =>
    ⟨(C.2.2 w hw').1, hw ⟨w, hw'⟩ (Finset.mem_univ _), (C.2.2 w hw').2⟩⟩
end TotallyRealModularity
end
end
section
open scoped Classical
open CharactersWithLocalConditions NumberField Filter
open AutomorphicRepresentationsGL (Cusp UC pz antiholomorphicExponents)
noncomputable section
namespace TotallyRealModularity.WeierstrassTwists

theorem ofM (up : RamanujanSelberg.Up) {K : Type} [Field K] [NumberField K] (M : Multiset (UC K)) :
    ∃ S : RamanujanSelberg.RealIsobaricSum K, S.Unitary ∧ S.rank = (M.map fun p => p.1.1).sum ∧
      (∀ v, (∀ p ∈ M, (p.1.2.loc v).Sph) → S.HasIsobaricSatakeParameters v (M.bind fun p => RamanujanSelberg.satR p.1.2 v)) ∧
      ∀ τ, S.HasIsobaricInfinitesimalCharacter τ (M.bind fun p => p.1.2.inf τ) := by
  choose f hn hs hi using up K
  set L := M.toList with hL
  have key : ∀ {β : Type} [AddCommMonoid β] (g : UC K → β), ∑ i : Fin L.length, g L[i.1] = (M.map g).sum := by
    intro β _ g
    rw [Fin.sum_univ_fun_getElem]
    conv_rhs => rw [← M.coe_toList]
    simp [hL]
  have mem : ∀ i : Fin L.length, L[i.1] ∈ M := fun i => by
    exact Multiset.mem_toList.1 (List.getElem_mem _)
  refine ⟨⟨L.length, fun i => f L[i.1], fun _ => 0⟩, fun _ => rfl, ?_, ?_, ?_⟩
  · show ∑ i : Fin L.length, (f L[i.1]).n = _
    simp only [hn]
    exact key (fun p => p.1.1)
  · intro v h
    refine ⟨fun i => RamanujanSelberg.satR L[i.1].1.2 v, fun i => hs _ v (h _ (mem i)), ?_⟩
    simp only [neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id']
    exact (key _).symm
  · intro τ
    refine ⟨fun i => L[i.1].1.2.inf τ, fun i => hi _ τ, ?_⟩
    simp only [Complex.ofReal_zero, add_zero, Multiset.map_id']
    exact (key _).symm

theorem conj_tr {k K : Type} [Field k] [NumberField k] [IsCMField k] [Field K] [NumberField K] [IsCMField K]
    (σ : K ≃+* k) (x : K) : σ (IsCMField.complexConj K x) = IsCMField.complexConj k (σ x) := by
  obtain ⟨φ⟩ : Nonempty (k →+* ℂ) := inferInstance
  apply φ.injective
  have h1 := IsCMField.complexEmbedding_complexConj (K := K) (φ.comp (σ : K →+* k)) x
  have h2 := IsCMField.complexEmbedding_complexConj (K := k) φ (σ x)
  simp only [RingHom.comp_apply, RingHom.coe_coe] at h1
  rw [h1, h2]

def un {k : Type} [Field k] [NumberField k] (c : Sigma fun n : ℕ => Cusp k (Fin n)) (h : 0 < c.1) : UC k :=
  if u : c.2.Unitary then (⟨c, h, u⟩ : UC k) else UC.one k

theorem un_val_of_unitary {k : Type} [Field k] [NumberField k] {c : Sigma fun n : ℕ => Cusp k (Fin n)} {h : 0 < c.1}
    (u : c.2.Unitary) : (un c h).1 = c := by
  have e : un c h = (⟨c, h, u⟩ : UC k) := dif_pos u
  rw [e]

theorem inf_A {k : Fld} [NumberField k] [IsCMField k] (A : AutomorphicTensorProduct.Isob k) (hC : ∀ w, TotallyRealFunctoriality.coI A w = {(1, 0), (-1, 0)})
    (τ : k →+* ℂ) : (A.bind fun c => c.f.inf τ) = {1 / 2, -1 / 2} := by
  have hc : (InfinitePlace.mk τ).IsComplex := IsTotallyComplex.isComplex _
  have hr : ¬ (InfinitePlace.mk τ).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 hc
  have h := hC ⟨_, hc⟩
  rw [TotallyRealFunctoriality.coI] at h
  by_cases he : τ = (InfinitePlace.mk τ).embedding
  · have e : ∀ c : AutomorphicTensorProduct.CF k, c.f.inf τ = pz (c.f.parC ⟨_, hc⟩) := fun c => by
      rw [Cusp.inf, dif_neg hr, if_pos he]
    simp only [e, pz]
    rw [← Multiset.map_bind, h]
    norm_num
  · have e : ∀ c : AutomorphicTensorProduct.CF k, c.f.inf τ = antiholomorphicExponents (c.f.parC ⟨_, hc⟩) := fun c => by
      rw [Cusp.inf, dif_neg hr, if_neg he]
    simp only [e, antiholomorphicExponents]
    rw [← Multiset.map_bind, h]
    norm_num
    exact Multiset.pair_comm _ _

theorem realJOf' : RealJOf := by
  intro tr md up gm gt rj K _ _ _ W _ hc h0 h1
  obtain ⟨f, k, _, _, _, _, s, σ, -, -, -, hcm⟩ := md.1 ℚ K
  have : IsCMField k := hcm inferInstance
  set W' := W.map (σ.symm : K →+* k) with hW'
  have hj : W'.j = σ.symm W.j := WeierstrassCurve.map_j _ _
  have hr : IsCMField.complexConj k W'.j = W'.j := by
    rw [hj, ← conj_tr σ.symm, hc]
  have hk : (W'.j : Qb) ∈ PolarisedDeformation.kp k := by
    rw [← PolarisedDeformation.kb.maximalReal_eq_maximalReal k]
    exact AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.coe_maximalRealSubfield_mem k ⟨W'.j, (IsCMField.complexConj_eq_self_iff (K := ↥k) _).1 hr⟩
  have n0 : W'.j ≠ 0 := by rw [hj]; exact (map_ne_zero _).2 h0
  have n1 : W'.j ≠ 1728 := by
    rw [hj]; intro e; apply h1
    have := congrArg σ e
    simp only [RingEquiv.apply_symm_apply] at this
    exact this.trans (map_ofNat σ 1728)
  obtain ⟨A, hU, hR, hC, hG⟩ := rj k W' hk n0 n1
  obtain ⟨ple, hp, hT⟩ := tr K k σ.symm
  choose T hT1 hTi hTv using hT
  set M : Multiset (UC K) := A.map fun c => T (un c.1 c.2) with hM
  obtain ⟨S, hSu, hSr, hSs, hSi⟩ := ofM up M
  have hu : ∀ c ∈ A, (un c.1 c.2).1 = c.1 := fun c hc => un_val_of_unitary (hU c hc)
  refine ⟨S, ?_, hSu, fun τ => ?_, fun v hv => ?_⟩
  · rw [hSr, hM, Multiset.map_map, ← hR, AutomorphicTensorProduct.rank]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun c hc => ?_)
    simp only [Function.comp_apply]
    rw [hT1, hu c hc]
  · have e : (M.bind fun p => p.1.2.inf τ) = {1 / 2, -1 / 2} := by
      rw [← inf_A A hC (τ.comp (σ : k →+* K)), hM, Multiset.bind_map]
      refine Multiset.bind_congr fun c hc => ?_
      have := hTi (un c.1 c.2) (τ.comp (σ : k →+* K))
      rw [show (τ.comp (σ : k →+* K)).comp (σ.symm : K →+* k) = τ by ext; simp] at this
      refine this.trans ?_
      show (un c.1 c.2).1.2.inf _ = _
      rw [hu c hc]
    rw [← e]; exact hSi τ
  · obtain ⟨b, hb⟩ := ((gm K W).1 v).1.1 hv
    have hb1 := ((gm K W).1 v).2 b hb
    set u := ModularityQuadraticParameters.pull σ v with hud
    obtain ⟨hq, hg⟩ := gt k K σ v u (ModularityQuadraticParameters.mem_pull σ v)
    have hb2 := hg W b hb
    have g' := (gm k W').1 u
    have hb3 := g'.2 b hb2
    have hpv : ple u = v := by
      refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun y => ?_)
      rw [hp, hud, ModularityQuadraticParameters.mem_pull]
      have : RingOfIntegers.mapRingHom (σ : k →+* K) (RingOfIntegers.mapRingHom (σ.symm : K →+* k) y) = y := by
        ext; simp
      rw [this]
    obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k u
    have e' : pl k P hP = u := IsDedekindDomain.HeightOneSpectrum.ext e
    obtain ⟨hsph, hsat⟩ := hG P hP (e' ▸ g'.1.2 ⟨b, hb2⟩)
    have hsph' : ∀ c ∈ A, (c.f.loc u).Sph := e' ▸ hsph
    have hsat' : AutomorphicTensorProduct.satI A u = sE W v := by
      have h := hsat
      rw [e'] at h
      rw [← ModularityQuadraticParameters.sE_eq_of_q_eq_of_a_eq hq (hb3.symm.trans hb1), ← h, ← e']
      rfl
    obtain ⟨r, r', hroots, hsum, hprod⟩ := ModularityStatementComparison.vieta ((a W v : ℂ) / (√(q v) : ℝ))
    refine ⟨r, r', ?_, hprod, ?_⟩
    · have e2 : (M.bind fun p => RamanujanSelberg.satR p.1.2 v) = {r, r'} := by
        rw [← hroots, ← sE, ← hsat', hM, Multiset.bind_map, AutomorphicTensorProduct.satI]
        refine Multiset.bind_congr fun c hc => ?_
        rw [← hpv]
        refine ((hTv (un c.1 c.2) u).2.1 ?_).trans ?_
        · show ((un c.1 c.2).1.2.loc u).Sph
          rw [hu c hc]; exact hsph' c hc
        · show RamanujanSelberg.satR (un c.1 c.2).1.2 u = _
          rw [hu c hc]; rfl
      rw [← e2]
      refine hSs v fun p hp' => ?_
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hp'
      rw [← hpv]
      refine (hTv _ u).1.2 ?_
      show ((un c.1 c.2).1.2.loc u).Sph
      rw [hu c hc]; exact hsph' c hc
    · rw [hsum]
      field_simp [ModularityQuadraticParameters.sqrt_ne (ModularityStatementComparison.q_pos v)]
end TotallyRealModularity.WeierstrassTwists
end
end
