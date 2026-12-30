import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealInducedVectors.CutoffIntegrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionRealPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem main : ConverseTheoremPreliminaries.St_r1 → ConverseTheoremPreliminaries.St_r2 → ConverseTheoremPreliminaries.InducedDerivativeBounds → ConverseTheoremPreliminaries.InducedDerivativeTranslateBounds → St_ext → DifferentiationUnderIntegralGL → ContinuousFunctionalCoefficients := by
  intro h1 h2 h3 h4 hext hdui n c l hbd hl f hf
  have : CompactSpace (O n) := isCompact_iff_compactSpace.mp (h2 n).1
  obtain ⟨hch, hsp, -, -⟩ := hext n c
  have hm : Mod (fun i => realQuasiCharacter₂ (c i)) := (hch hbd).1
  have hs : ∀ f ∈ SmoothRealPrincipalSeries n c, IsSmoothOnRealGroup f := fun f hf => hf.2
  obtain ⟨N, L, hL⟩ := hb h1 hs hsp hl
  have hR : ∀ {F}, F ∈ SmoothRealPrincipalSeries n c → ∀ z, (fun x => F (x * z)) ∈ SmoothRealPrincipalSeries n c := fun hF z => ⟨ind_R hF.1 z, smooth_rightTranslate₃ h1 hF.2 z⟩
  have hlR : ∀ {F}, F ∈ SmoothRealPrincipalSeries n c → ∀ z, l (fun x => F (x * z)) = L (ph N (fun x => F (x * z))) :=
    fun hF z => hL _ (hR hF z)
  have hct : ∀ M, Continuous fun z => ph M (fun x => f (x * z)) := continuous_seminorm_right_translate h1 h3 h4 hm hf.2 hf.1
  refine ⟨?_, fun f' β hβ hcv => ?_⟩
  · have : (fun g => l fun x => f (x * g)) = fun g => L (ph N fun x => f (x * g)) := funext (hlR hf)
    rw [this]; exact L.continuous.comp (hct N)
  set μ := muM (volume : Measure ℝ) n n
  have hcv' : ∀ g, f' g = ∫ x, β x * f (g * un x) ∂μ := fun g => by
    rw [hcv g]; congr 1; funext x; rw [extendByZero_mul_cutoff hβ]; rfl
  have hcQ : ∀ (g : GL (Fin n) ℝ) w h, Continuous fun z => wd w (fun y => f (y * (g * z))) h := by
    intro g w h
    obtain ⟨C, -, hC⟩ := exists_one_le_entryBound₂ h
    obtain ⟨K, hK⟩ := exists_iwasawa_factor_bound h2 hm C (n := n)
    obtain ⟨o, ho, a, -, ha⟩ := hK h hC
    have e1 : (fun z => wd w (fun y => f (y * (g * z))) h) = fun z => a * wd w (fun y => f (y * (g * z))) o :=
      funext fun z => ha _ (ind_wd h1 (smooth_rightTranslate₃ h1 hf.2 _) (ind_R hf.1 _) w)
    obtain ⟨s, hs⟩ := wl'_surj (N := w.length) w le_rfl
    have e2 : (fun z => wd w (fun y => f (y * (g * z))) o) = fun z => ph w.length (fun y => f (y * (g * z))) s ⟨o, ho⟩ :=
      funext fun z => by rw [wordDerivFamily_apply h1 (smooth_rightTranslate₃ h1 hf.2 _), hs]
    rw [e1]
    refine continuous_const.mul ?_
    rw [e2]
    exact (continuous_eval_const (⟨o, ho⟩ : O n)).comp ((continuous_apply s).comp
      ((hct w.length).comp (continuous_const.mul continuous_id)))
  have hcP : ∀ (g : GL (Fin n) ℝ) M, Continuous fun z => ph M (fun y => f (y * (g * z))) :=
    fun g M => (hct M).comp (continuous_const.mul continuous_id)
  let Fx : GL (Fin n) ℝ → Mx n ℝ → GL (Fin n) ℝ → ℂ := fun g x => β x • fun h => f (h * (g * un x))
  have wdFx : ∀ g x w, wd w (Fx g x) = β x • wd w (fun h => f (h * (g * un x))) :=
    fun g x w => wd_smul h1 (smooth_rightTranslate₃ h1 hf.2 _) _ w
  have key : ∀ g, IsSmoothOnRealGroup (fun h => ∫ x, Fx g x h ∂μ) ∧ ∀ w h, wd w (fun h => ∫ x, Fx g x h ∂μ) h = ∫ x, wd w (Fx g x) h ∂μ := by
    intro g
    refine hdui n (Mx n ℝ) μ (Fx g) (fun x => smooth_smul_function h1 (smooth_rightTranslate₃ h1 hf.2 _) _) (fun w h => ?_) (fun w C => ?_)
    · have : (fun x => wd w (Fx g x) h) = fun x => β x • (fun z => wd w (fun y => f (y * (g * z))) h) (un x) :=
        funext fun x => by rw [wdFx]; rfl
      rw [this]; exact (cont_cut hβ (hcQ g w h)).aestronglyMeasurable
    · obtain ⟨K, hK⟩ := exists_iwasawa_factor_bound h2 hm C (n := n)
      refine ⟨fun x => K * ‖β x • ph w.length (fun y => f (y * (g * un x)))‖,
        ((int_cut hβ (hcP g w.length)).norm.const_mul K), fun x h hh => ?_⟩
      obtain ⟨o, ho, a, haK, ha⟩ := hK h hh
      have hK0 : 0 ≤ K := (norm_nonneg a).trans haK
      rw [wdFx, Pi.smul_apply, norm_smul, ha _ (ind_wd h1 (smooth_rightTranslate₃ h1 hf.2 _) (ind_R hf.1 _) w), norm_mul]
      dsimp only; rw [norm_smul]
      have hb := PB_norm_ph h1 (N := w.length) (smooth_rightTranslate₃ h1 hf.2 (g * un x)) w le_rfl o ho
      calc ‖β x‖ * (‖a‖ * ‖wd w (fun h => f (h * (g * un x))) o‖)
          ≤ ‖β x‖ * (K * ‖ph w.length (fun y => f (y * (g * un x)))‖) := by gcongr
        _ = _ := by ring
  have hRf' : ∀ g, (fun h => f' (h * g)) = fun h => ∫ x, Fx g x h ∂μ := fun g => funext fun h => by
    rw [hcv' (h * g)]; congr 1; funext x
    show β x * f (h * g * un x) = β x * f (h * (g * un x)); rw [mul_assoc]
  have hsm : IsSmoothOnRealGroup f' := by
    have := (key 1).1; rw [← hRf' 1] at this; simpa only [mul_one] using this
  have hind : Ind (fun i => realQuasiCharacter₂ (c i)) f' := by
    intro y t h hy
    rw [hcv' (y * dg t * h), hcv' h, ← integral_const_mul]; congr 1; funext x
    rw [mul_assoc (y * dg t) h (un x), hf.1 y t (h * un x) hy]; ring
  have hf'V : f' ∈ SmoothRealPrincipalSeries n c := ⟨hind, hsm⟩
  refine ⟨hf'V, fun g => ?_⟩
  have hint := int_cut hβ (hcP g N)
  have phI : ph N (fun h => f' (h * g)) = ∫ x, β x • ph N (fun y => f (y * (g * un x))) ∂μ := by
    funext s; ext o
    have e := (((ContinuousMap.evalCLM ℂ o : C(O n, ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj s : (BoundedLengthWord n N → C(O n, ℂ)) →L[ℂ] C(O n, ℂ)))).integral_comp_comm hint
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousMap.evalCLM_apply] at e
    rw [← e, wordDerivFamily_apply h1 (smooth_rightTranslate₃ h1 hsm g), hRf' g, (key g).2]
    congr 1; funext x
    rw [wdFx, Pi.smul_apply, Pi.smul_apply, ContinuousMap.smul_apply, wordDerivFamily_apply h1 (smooth_rightTranslate₃ h1 hf.2 _)]
  show l (fun x => f' (x * g)) = ∫ x, ex0 (fun y => l fun x => f (x * (g * y))) x * β x ∂μ
  rw [hlR hf'V g, phI, ← L.integral_comp_comm hint]
  congr 1; funext x
  rw [extendByZero_mul_cutoff hβ, L.map_smul, smul_eq_mul, ← hlR hf (g * un x)]

end GeneralLinearForms.GodementJacquet.ConvolutionRealPlace
