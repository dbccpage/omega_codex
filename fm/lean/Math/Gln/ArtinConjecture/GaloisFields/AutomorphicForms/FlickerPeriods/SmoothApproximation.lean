import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FlickerPeriods.SmoothPeriodStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RadialAverage
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.ArchimedeanOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.BoundedAndSmooth
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField Filter MeasureTheory Topology Set
open scoped Classical Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.SmoothPeriodConvolution

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem per_conv {Y : Type} [MeasurableSpace Y] (l : Measure Y)
    [IsFiniteMeasure l] {p : Y → RankinSelbergTheory.G K n} (hp : Measurable p)
    {φ : RankinSelbergTheory.G K n → ℂ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C) (hP : ∫ y, φ (p y) ∂l ≠ 0) :
    ∃ W ∈ 𝓝 (1 : RankinSelbergTheory.G K n), ∀ {X : Type} [MeasurableSpace X] (ν : Measure X) [SFinite ν] (q : X → RankinSelbergTheory.G K n),
      Measurable q → ∀ k : X → ℝ, Integrable k ν → (∀ x, 0 ≤ k x) → ∫ x, k x ∂ν = 1 →
      (∀ x, k x ≠ 0 → q x ∈ W) → ∫ y, (∫ x, (k x : ℂ) * φ (p y * q x) ∂ν) ∂l ≠ 0 := by
  obtain ⟨P, rfl⟩ : ∃ P, P = fun u => ∫ y, φ (p y * u) ∂l := ⟨_, rfl⟩
  have hc : Continuous fun u => ∫ y, φ (p y * u) ∂l :=
    continuous_of_dominated (fun u => (hφ.measurable.comp (hp.mul_const u)).aestronglyMeasurable)
      (fun u => .of_forall fun y => hC _) (integrable_const _) (.of_forall fun y => by fun_prop)
  obtain ⟨P1, e1⟩ : ∃ c, c = ∫ y, φ (p y) ∂l := ⟨_, rfl⟩
  have h1 : 0 < ‖P1‖ / 2 := by rw [e1]; positivity
  refine ⟨{u | ‖(∫ y, φ (p y * u) ∂l) - P1‖ ≤ ‖P1‖ / 2},
    ((hc.sub continuous_const).norm.tendsto' 1 0 (by simp [e1])).eventually_le_const h1, fun {X} _ ν _ q hq k ki k0 k1 kW hz => ?_⟩
  have kc : Integrable (fun x => (k x : ℂ)) ν := ki.ofReal
  have f := RankinSelbergTheory.E5.fubini_integral_convolution_swap₂ kc hq hφ hC l hp (η := fun _ => (1 : ℂ)) (integrable_const _)
  simp only [mul_one] at f
  rw [f] at hz
  have bd : ∀ u, ‖∫ y, φ (p y * u) ∂l‖ ≤ ∫ _y, C ∂l := fun u =>
    norm_integral_le_of_norm_le (integrable_const _) (.of_forall fun y => hC _)
  have i1 : Integrable (fun x => (k x : ℂ) * ∫ y, φ (p y * q x) ∂l) ν :=
    kc.mul_bdd (hc.measurable.comp hq).aestronglyMeasurable (.of_forall fun x => bd _)
  have e : (∫ x, (k x : ℂ) * ∫ y, φ (p y * q x) ∂l ∂ν) - P1
      = ∫ x, (k x : ℂ) * ((∫ y, φ (p y * q x) ∂l) - P1) ∂ν := by
    simp only [mul_sub]
    rw [integral_sub i1 (kc.mul_const _), integral_mul_const, integral_complex_ofReal, k1]
    simp
  have : ‖(∫ x, (k x : ℂ) * ∫ y, φ (p y * q x) ∂l ∂ν) - P1‖ ≤ ∫ x, k x * (‖P1‖ / 2) ∂ν := by
    rw [e]
    refine norm_integral_le_of_norm_le (ki.mul_const _) (.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (k0 x)]
    by_cases hx : k x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_left (kW x hx) (k0 x)
  rw [hz, zero_sub, norm_neg, integral_mul_const, k1, one_mul] at this
  linarith

theorem smooth_near (hn : 0 < n) (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (hu : π.Unitary) {Y : Type} [MeasurableSpace Y]
    (l : Measure Y) [IsFiniteMeasure l] {p : Y → RankinSelbergTheory.G K n} (hp : Measurable p)
    {φ : RankinSelbergTheory.G K n → ℂ} (hm : φ ∈ π.1) {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C) (hP : ∫ y, φ (p y) ∂l ≠ 0) :
    ∃ ψ ∈ π.1, RankinSelbergTheory.IsSmoothBoundedCuspidal ψ ∧ ∫ y, ψ (p y) ∂l ≠ 0 := by
  letI : MeasurableSpace (RankinSelbergTheory.GF K n) := borel _
  haveI : BorelSpace (RankinSelbergTheory.GF K n) := ⟨rfl⟩
  have qF : Continuous fun x : RankinSelbergTheory.GF K n => ((1, x) : RankinSelbergTheory.G K n) := continuous_const.prodMk continuous_id
  obtain ⟨W, hW, key⟩ := per_conv l hp (π.cont hm) hC hP
  have nW : (fun x : RankinSelbergTheory.GF K n => ((1, x) : RankinSelbergTheory.G K n)) ⁻¹' W ∈ 𝓝 1 := qF.continuousAt.preimage_mem_nhds hW
  obtain ⟨J, Jo, Jc, JW⟩ := LocalHarmonicAnalysis.NumberFieldFlath.locallyProfinite_GL_finiteAdeles (n := n) _ nW
  haveI : CompactSpace J := isCompact_iff_compactSpace.1 Jc
  let m : Measure J := Measure.haar
  let r : ℝ := (m.real univ)⁻¹
  have Jp : 0 < m.real univ := ENNReal.toReal_pos (isOpen_univ.measure_pos m univ_nonempty).ne' (measure_ne_top _ _)
  have ki : Integrable (fun _ : J => r) m := integrable_const _
  have k1 : ∫ _x, r ∂m = 1 := by
    rw [integral_const, smul_eq_mul, mul_inv_cancel₀ Jp.ne']
  have qJ : Measurable fun x : J => ((1, x.1) : RankinSelbergTheory.G K n) := (qF.comp continuous_subtype_val).measurable
  have P2 := key m _ qJ (fun _ => r) ki (fun _ => (inv_pos.2 Jp).le) k1 (fun x _ => JW x.2)
  obtain ⟨φ2, e2⟩ : ∃ φ2, φ2 = fun g => ∫ x : J, (r : ℂ) * φ (g * (1, x.1)) ∂m := ⟨_, rfl⟩
  have m2 : φ2 ∈ π.1 := e2 ▸ RankinSelbergTheory.E5.convolution_right_mem ki.ofReal qJ (π.cont hm) hC hm
  have fix2 : RankinSelbergTheory.Fix J φ2 := fun u hu g => by
    subst e2
    show ∫ x : J, (r : ℂ) * φ (g * (1, u) * (1, x.1)) ∂m = ∫ x : J, (r : ℂ) * φ (g * (1, x.1)) ∂m
    conv_rhs => rw [← integral_mul_left_eq_self _ (⟨u, hu⟩ : J)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [mul_assoc]
  have b2 : ∀ g, ‖φ2 g‖ ≤ (∫ _x : J, ‖(r : ℂ)‖ ∂m) * C := by
    subst e2
    exact RankinSelbergTheory.E5.norm_convolution_right_le ki.ofReal qJ (π.cont hm) hC
  have P2' : ∫ y, φ2 (p y) ∂l ≠ 0 := by subst e2; exact P2
  let ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K n) := Measure.haar
  have qI : Continuous fun x : RankinSelbergTheory.ArchimedeanGL₃ K n => ((x, 1) : RankinSelbergTheory.G K n) := continuous_id.prodMk continuous_const
  obtain ⟨W', hW', key'⟩ := per_conv l hp (π.cont m2) b2 P2'
  haveI := LocalHarmonicAnalysis.StrongMultiplicityOne₂.isMulRightInvariant_archimedeanGL ν
  obtain ⟨a, t, a0, a1, aW⟩ := LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.approx (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (AutomorphicRepresentationsGL.RP K) (AutomorphicRepresentationsGL.CP K) n) ν
    (qI.continuousAt.preimage_mem_nhds (x := 1) hW')
  have ai : Integrable (fun x : RankinSelbergTheory.ArchimedeanGL₃ K n => a (RankinSelbergTheory.rI x)) ν := by
    simpa using ((RankinSelbergTheory.WhittakerModels.tc t).1.integrable_of_hasCompactSupport (μ := ν) (RankinSelbergTheory.WhittakerModels.tc t).2).re
  have P3 := key' ν _ qI.measurable (fun x => a (RankinSelbergTheory.rI x)) ai (fun x => a0 _) a1 aW
  refine ⟨fun g => ∫ x, (a (RankinSelbergTheory.rI x) : ℂ) * φ2 (g * (x, 1)) ∂ν, ?_,
    RankinSelbergTheory.S1.scOf K n π hn hu ν inferInstance φ2 m2 J Jo fix2 _ t, P3⟩
  exact RankinSelbergTheory.E5.convolution_right_mem ai.ofReal qI.measurable (π.cont m2) b2 m2

end ArtinGaloisProofs.SmoothPeriodConvolution
