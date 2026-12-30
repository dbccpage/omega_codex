import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.WhittakerRays (act)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m : ℕ}
namespace Cv


instance instCountableGeneralLinearGroupFin_automorphicForms : Countable (GL (Fin m) k) := by
  have := (reduction_theory_quotient_measure k m m).1
  exact (Equiv.subtypeUnivEquiv fun γ => ((reductionTheory_matrix_holds k m).z0 γ).2.2.2.2.1).symm.injective.countable

instance : FirstCountableTopology (G k m) := TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
instance : MeasurableSingletonClass (G k m) := OpensMeasurableSpace.toMeasurableSingletonClass
instance (s : Finset (G k m)) : MeasurableSingletonClass s := Subtype.instMeasurableSingletonClass
instance instSFiniteGAVol_automorphicForms : SFinite (RamanujanBound.Change.vol m k) := by unfold RamanujanBound.Change.vol; infer_instance

section
variable {X : Type} [MeasurableSpace X] {ν : Measure X} {κ : X → ℂ} {j : X → G k m} {f : G k m → ℂ}

theorem int_mul (hκ : Integrable κ ν) (hj : Measurable j) (hf : Arcs.Bc f) (g : G k m) : Integrable (fun x => κ x * f (g * j x)) ν := by
  obtain ⟨hc, C, hC⟩ := hf
  exact hκ.mul_bdd (c := C) ((hc.comp (continuous_const_mul g)).measurable.comp hj).aestronglyMeasurable (.of_forall fun x => hC _)

theorem bc (hκ : Integrable κ ν) (hj : Measurable j) (hf : Arcs.Bc f) : Arcs.Bc (cv ν κ j f) := by
  obtain ⟨hc, C, hC⟩ := id hf
  have hb (g x) : ‖κ x * f (g * j x)‖ ≤ ‖κ x‖ * C := by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  exact ⟨continuous_of_dominated (bound := fun x => ‖κ x‖ * C) (fun g => (int_mul hκ hj hf g).1) (fun g => .of_forall (hb g)) (hκ.norm.mul_const C)
    (.of_forall fun x => continuous_const.mul (hc.comp (continuous_mul_const _))), _,
    fun g => norm_integral_le_of_norm_le (hκ.norm.mul_const C) (.of_forall (hb g))⟩

theorem enorm_le (g : G k m) : ‖cv ν κ j f g‖ₑ ≤ ∫⁻ x, ‖κ x‖ₑ * ‖f (g * j x)‖ₑ ∂ν :=
  (enorm_integral_le_lintegral_enorm _).trans (by simp only [enorm_mul, le_refl])

theorem meas (hj : Measurable j) (hf : Continuous f) (g : G k m) : Measurable fun x => ‖f (g * j x)‖ₑ :=
  ((hf.comp (continuous_const_mul g)).measurable.comp hj).enorm

theorem sb (hκ : Integrable κ ν) (hj : Measurable j) (hf : Arcs.Bc f) {p B} (h : ModulusSumsBounded p f B) : ModulusSumsBounded p (cv ν κ j f) ((∫⁻ x, ‖κ x‖ₑ ∂ν) * B) := fun g => by
  refine (ENNReal.tsum_le_tsum fun γ => enorm_le _).trans ?_
  rw [← lintegral_tsum fun γ => hκ.1.enorm.fun_mul (meas hj hf.1 _).aemeasurable, ← lintegral_mul_const'' _ hκ.1.enorm]
  refine lintegral_mono fun x => ?_
  simp only [ENNReal.tsum_mul_left, mul_assoc]
  exact mul_le_mul_right (h _) _

theorem n2_sq (hf : Continuous f) : Arcs.n2 f ^ 2 = ∫⁻ g, ‖f g‖ₑ ^ 2 ∂(RamanujanBound.Change.vol m k) := by
  have := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := RamanujanBound.Change.vol m k) (p := 2) two_ne_zero hf.aestronglyMeasurable
  simpa [Arcs.n2] using this

theorem cs {a b : X → ℝ≥0∞} (ha : AEMeasurable a ν) (hb : AEMeasurable b ν) :
    (∫⁻ x, a x * b x ∂ν) ^ 2 ≤ (∫⁻ x, a x ^ 2 ∂ν) * ∫⁻ x, b x ^ 2 ∂ν := by
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two ha hb
  refine (pow_le_pow_left' this 2).trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

theorem n2_le [SFinite ν] (hκ : Integrable κ ν) (hj : Measurable j) (hf : Arcs.Aut f) : Arcs.n2 (cv ν κ j f) ≤ (∫⁻ x, ‖κ x‖ₑ ∂ν) * Arcs.n2 f := by
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, n2_sq (bc hκ hj hf.1).1, n2_sq hf.1.1]
  have sq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have h1 (g) : ‖cv ν κ j f g‖ₑ ^ 2 ≤ (∫⁻ x, ‖κ x‖ₑ ∂ν) * ∫⁻ x, ‖κ x‖ₑ * ‖f (g * j x)‖ₑ ^ 2 ∂ν := by
    have := cs (hκ.1.enorm.pow_const (1 / 2 : ℝ)) ((hκ.1.enorm.pow_const (1 / 2 : ℝ)).fun_mul (meas hj hf.1.1 g).aemeasurable)
    simp only [← mul_assoc, ← pow_two, mul_pow, sq] at this
    exact (pow_le_pow_left' (enorm_le g) 2).trans this
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ hκ.2.ne, lintegral_lintegral_swap, pow_two, mul_assoc]
  · congr 1
    rw [← lintegral_mul_const'' _ hκ.1.enorm]
    refine lintegral_congr fun x => ?_
    rw [lintegral_const_mul' _ _ enorm_ne_top, RamanujanBound.Change.lintegral_vol_mul (f := fun g => ‖f g‖ₑ ^ 2) fun γ g => by rw [hf.2]]
  · exact hκ.1.enorm.comp_snd.mul ((hf.1.1.measurable.comp (measurable_fst.mul (hj.comp measurable_snd))).enorm.pow_const 2).aemeasurable

theorem aut (hκ : Integrable κ ν) (hj : Measurable j) (hf : Arcs.Aut f) : Arcs.Aut (cv ν κ j f) :=
  ⟨bc hκ hj hf.1, fun γ g => by simp only [cv, mul_assoc, hf.2]⟩

theorem swap [SFinite ν] (hκ : Integrable κ ν) (hj : Measurable j) (hf : Arcs.Bc f) {Y : Type} [MeasurableSpace Y] {ν' : Measure Y} [SFinite ν'] {κ' : Y → ℂ}
    {j' : Y → G k m} (hκ' : Integrable κ' ν') (hj' : Measurable j') (h : ∀ x y, Commute (j x) (j' y)) :
    cv ν κ j (cv ν' κ' j' f) = cv ν' κ' j' (cv ν κ j f) := by
  funext g
  obtain ⟨hc, C, hC⟩ := hf
  simp only [cv, ← integral_const_mul]
  rw [integral_integral_swap]
  · congr 1; ext y; congr 1; ext x
    rw [mul_assoc g, (h x y).eq, mul_assoc g]; ring
  · have e : Measurable fun z : X × Y => f (g * j z.1 * j' z.2) := hc.measurable.comp (((hj.comp measurable_fst).const_mul g).mul (hj'.comp measurable_snd))
    have := (hκ.mul_prod hκ').mul_bdd (c := C) e.aestronglyMeasurable (.of_forall fun x => hC _)
    simpa only [mul_assoc, Function.uncurry_def] using this
end

theorem act_eq (μ : G k m →₀ ℂ) (f : G k m → ℂ) : act μ f = cv (X := μ.support) .count (fun x => μ x) (↑) f := by
  funext g
  rw [cv, integral_count, act, Finsupp.sum, ← Finset.sum_coe_sort]

end Cv
open Cv in
theorem convolutionProperties_holds (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : ConvolutionProperties k where
  one _ _ _ _ _ _ _ _ hκ hj hf := ⟨bc hκ hj hf, fun _ _ => sb hκ hj hf, fun h => ⟨aut hκ hj h, n2_le hκ hj h⟩, fun μ h => by
    rw [act_eq, act_eq]; exact Cv.swap hκ hj hf .of_finite measurable_subtype_coe fun x y => h x y y.2,
    fun _ _ _ _ _ _ hκ' hj' h => Cv.swap hκ hj hf hκ' hj' h⟩
  act m μ := by
    have hκ : Integrable (fun x : μ.support => μ x) .count := .of_finite
    refine ⟨(∫⁻ x : μ.support, ‖μ x‖ₑ ∂.count).toNNReal, fun f hf => ?_⟩
    rw [act_eq, ENNReal.coe_toNNReal hκ.2.ne]
    exact ⟨bc hκ measurable_subtype_coe hf, fun _ _ => sb hκ measurable_subtype_coe hf,
      fun h => ⟨aut hκ measurable_subtype_coe h, n2_le hκ measurable_subtype_coe h⟩⟩

end GeneralLinearForms.Steinberg
