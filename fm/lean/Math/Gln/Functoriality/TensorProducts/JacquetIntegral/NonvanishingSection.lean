import Gln.Functoriality.TensorProducts.JacquetIntegral.Defs
import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.PeterWeylAveraging
import Gln.Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.PeterWeyl
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.Convergence
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace FontaineMazurTheory.J.NonvanishingJacquetSection
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R UnitaryWhittaker.SectionKernelFamily
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {m : ℕ} {lN : Measure (ArchUnipotent K m)} [lN.IsHaarMeasure]
theorem tube {f : ArchimedeanGL₃ K m → ℂ} (hf : Continuous f) (x₀ : ArchimedeanGL₃ K m) {δ : ℝ} (δ0 : 0 < δ) :
    ∀ᶠ x in 𝓝 x₀, ∀ κ : ArchimedeanMaximalCompact K m, ‖f (kI κ * x) - f (kI κ * x₀)‖ ≤ δ := by
  have c1 : Continuous fun z : ArchimedeanGL₃ K m × ArchimedeanMaximalCompact K m => f (kI z.2 * z.1) := hf.comp ((ArchimedeanHeightBounds.continuous_maximalCompactInclusion₂.comp continuous_snd).mul continuous_fst)
  have c2 : Continuous fun z : ArchimedeanGL₃ K m × ArchimedeanMaximalCompact K m => f (kI z.2 * x₀) := hf.comp ((ArchimedeanHeightBounds.continuous_maximalCompactInclusion₂.comp continuous_snd).mul continuous_const)
  have cc := (c1.sub c2).norm
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := x₀) (K := (univ : Set (ArchimedeanMaximalCompact K m)))
    (P := fun x κ => ‖f (kI κ * x) - f (kI κ * x₀)‖ < δ) fun κ _ => by
      refine cc.continuousAt.eventually (gt_mem_nhds ?_)
      simpa using δ0
  exact this.mono fun x hx κ => (hx κ (mem_univ _)).le
theorem jac_diff {μ : Par K m} {C : ℝ} (hC : ∀ e l f (M : ℝ), Sect e l μ f → (∀ κ, ‖f (kI κ)‖ ≤ M) → ∀ g,
      Integrable (fun u : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * u.1 * g)) lN ∧ ∫ u, ‖f (ArchimedeanAntidiagonal K m * u.1 * g)‖ ∂lN ≤ C * M * phI μ g)
    {e l} {f : ArchimedeanGL₃ K m → ℂ} (hf : Sect e l μ f) {x x₀ : ArchimedeanGL₃ K m} {δ : ℝ} (hx : ∀ κ : ArchimedeanMaximalCompact K m, ‖f (kI κ * x) - f (kI κ * x₀)‖ ≤ δ) :
    ‖Jac lN f x - Jac lN f x₀‖ ≤ C * δ * phI μ (1 : ArchimedeanGL₃ K m) := by
  have s1 := sect_rt' hf x
  have s2 := sect_rt' hf x₀
  obtain ⟨M1, h1⟩ := exists_bound_on_maximalCompact s1.1
  obtain ⟨M2, h2⟩ := exists_bound_on_maximalCompact s2.1
  have s := ArchimedeanHeightBounds.sect_lin s1 s2 1 1
  have b := hC e l _ δ s (fun κ => by rw [one_mul, one_mul]; exact hx κ) 1
  have e1 := ArchimedeanHeightBounds.jac_lin (f₁ := fun g => f (g * x)) (f₂ := fun g => f (g * x₀)) (hC e l _ M1 s1 h1 1).1 (hC e l _ M2 s2 h2 1).1 1 1
  have e2 := jac_rt' lN f x 1
  have e3 := jac_rt' lN f x₀ 1
  rw [one_mul] at e2 e3
  rw [e2, e3, one_mul, one_mul] at e1
  rw [← e1]
  exact (jac_le (f := fun g => 1 * f (g * x) - 1 * f (g * x₀)) b.1).trans b.2
theorem jac_cont {μ : Par K m} (hμ : μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ)) {e l} {f : ArchimedeanGL₃ K m → ℂ} (hf : Sect e l μ f) :
    Continuous (Jac lN f) := by
  obtain ⟨C, hC⟩ := jac_bd UnitaryWhittaker.jac0_holds lN hμ
  refine continuous_iff_continuousAt.2 fun x₀ => Metric.continuousAt_iff'.2 fun ε hε => ?_
  have P0 : 0 ≤ phI μ (1 : ArchimedeanGL₃ K m) := phI_nonneg _ _
  have D0 : 0 < |C| * phI μ (1 : ArchimedeanGL₃ K m) + 1 := by positivity
  have δ0 := div_pos hε D0
  filter_upwards [tube hf.1 x₀ δ0] with x hx
  rw [dist_eq_norm]
  refine (jac_diff hC hf hx).trans_lt ?_
  generalize phI μ (1 : ArchimedeanGL₃ K m) = P at *
  have e : (|C| * P + 1) * (ε / (|C| * P + 1)) = ε := mul_div_cancel₀ _ D0.ne'
  generalize ε / (|C| * P + 1) = δ at *
  have : C * δ * P ≤ |C| * δ * P := by gcongr; exact le_abs_self C
  nlinarith
theorem blockCondition_integral_translate {k : RP K → Fin m → ℕ} {f : ArchimedeanGL₃ K m → ℂ} (hf : Continuous f) (hb : Blk k f) {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν] {α : Y → ℂ} (hα : Continuous α)
    {j : Y → ArchimedeanGL₃ K m} (hj : Continuous j) : Blk k fun x => ∫ y, α y * f (x * j y) ∂ν := by
  intro w i i' hk hij r hr p g hp
  have hne : i ≠ i' := fun e => by rw [e] at hij; omega
  have rc := r_cont hne hr
  have tp : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  set H : ℝ × Y → ℂ := fun q => α q.2 * f ((jR w (r q.1) : G K m).1 * g * j q.2) * Complex.exp (-(p * q.1 * Complex.I)) with hH
  have Hc : Continuous H := ((hα.comp continuous_snd).mul (hf.comp ((((continuous_jR₂ w).comp (rc.comp continuous_fst)).mul
    continuous_const).mul (hj.comp continuous_snd)))).mul (by fun_prop)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod (isCompact_univ (X := Y))).exists_bound_of_continuousOn Hc.continuousOn
  have Hi : Integrable H ((volume.restrict (Ioc 0 (2 * Real.pi))).prod ν) := by
    refine (integrable_const M).mono' Hc.aestronglyMeasurable ?_
    rw [Measure.restrict_prod_eq_prod_univ]
    refine (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun q hq => hM q ⟨Ioc_subset_Icc_self hq.1, trivial⟩
  have e1 : ∀ θ : ℝ, (∫ y, α y * f ((jR w (r θ) : G K m).1 * g * j y) ∂ν) * Complex.exp (-(p * θ * Complex.I)) = ∫ y, H (θ, y) ∂ν := fun θ => by
    simp only [hH]
    rw [← integral_mul_const]
  simp only [e1]
  rw [intervalIntegral.integral_of_le tp, integral_integral_swap Hi]
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  have := hb w i i' hk hij r hr p (g * j y) hp
  rw [intervalIntegral.integral_of_le tp] at this
  show ∫ θ in Ioc 0 (2 * Real.pi), H (θ, y) = 0
  have e2 : ∀ θ : ℝ, H (θ, y) = α y * (f ((jR w (r θ) : G K m).1 * (g * j y)) * Complex.exp (-(p * θ * Complex.I))) := fun θ => by
    simp only [hH]; rw [mul_assoc (α y), mul_assoc _ g]
  simp only [e2]
  rw [integral_const_mul]
  exact mul_eq_zero_of_right _ this
end FontaineMazurTheory.J.NonvanishingJacquetSection
namespace FontaineMazurTheory.J
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R UnitaryWhittaker.SectionKernelFamily NonvanishingJacquetSection
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
theorem kfNz : KfNz := by
  intro K _ _ m e l k c lN ν hl hν hk hp hc f hf h0
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 h0
  have cp : CompactSpace (ArchimedeanMaximalCompactGL K m) := isCompact_iff_compactSpace.1 (LocalHarmonicAnalysis.NumberFieldFlath.archimedeanMatrixGroup K m).cpt
  have jc := jac_cont (lN := lN) hc hf.1
  obtain ⟨α, hα, lf, -, hi⟩ := SymplecticTransfer.E5.exists_leftFinite_peterWeyl_integral_ne_zero (K := ArchimedeanMaximalCompactGL K m) WhittakerFunctionals.peterWeylDensity_holds (T := fun κ => Jac lN f (g₀ * κ.1))
    (jc.comp (continuous_const.mul continuous_subtype_val)) (Function.ne_iff.2 ⟨1, by simpa using hg₀⟩)
  set μ := SymplecticTransfer.normalizedHaar (ArchimedeanMaximalCompactGL K m) univ with hμ
  have fm : IsFiniteMeasure μ := inferInstance
  have me : MeasurableEmbedding (Subtype.val : ArchimedeanMaximalCompactGL K m → ArchimedeanGL₃ K m) :=
    MeasurableEmbedding.subtype_coe (LocalHarmonicAnalysis.NumberFieldFlath.archimedeanMatrixGroup K m).cpt.isClosed.measurableSet
  set κ : ArchimedeanGL₃ K m → ℂ := fun x => if h : x ∈ ArchimedeanMaximalCompactGL K m then α ⟨x, h⟩ else 0 with hκ
  have κv : ∀ y : ArchimedeanMaximalCompactGL K m, κ y.1 = α y := fun y => by simp [hκ, y.2]
  have rk : ∀ (F : ArchimedeanGL₃ K m → ℂ) g, RightConvolution₃ (μ.map Subtype.val) κ F g = ∫ y, α y * F (g * y.1) ∂μ := fun F g => by
    rw [RightConvolution₃, me.integral_map]; simp only [κv]
  have km : AEStronglyMeasurable κ (μ.map Subtype.val) := me.aestronglyMeasurable_map_iff.2 (by
    have : κ ∘ Subtype.val = α := funext κv
    rw [this]; exact hα.aestronglyMeasurable)
  have ki : ∀ r : ℕ, Integrable (fun x => ‖κ x‖ * ht x ^ r) (μ.map Subtype.val) := fun r => me.integrable_map_iff.2 (by
    have : (fun x => ‖κ x‖ * ht x ^ r) ∘ (Subtype.val : ArchimedeanMaximalCompactGL K m → ArchimedeanGL₃ K m) = fun y => ‖α y‖ * ht y.1 ^ r := funext fun y => by simp [κv]
    rw [this]
    exact (hα.norm.mul ((ArchimedeanWhittakerTheory.ht_cont.comp continuous_subtype_val).pow r)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have ef : RightConvolution₃ (μ.map Subtype.val) κ f = fun x => ∫ y, α y * f (x * y.1) ∂μ := funext (rk f)
  obtain ⟨C, r, hb⟩ := (fa_section_mul_Ph hf.1).b1 (bp k c)
  simp only [sub_self, HolomorphicParameterIntegrals.archimedeanIwasawaPower_zero, mul_one] at hb
  obtain ⟨C', r', hJ⟩ := jac_pol (lN := lN) UnitaryWhittaker.jac0_holds hc hf.1
  refine ⟨RightConvolution₃ (μ.map Subtype.val) κ f, ⟨⟨ArchimedeanHeightBounds.rk_sect hf.1 hb km (ki r), ef ▸ blockCondition_integral_translate hf.1.1 hf.2 μ hα continuous_subtype_val⟩, ?_⟩,
    Function.ne_iff.2 ⟨g₀, ?_⟩⟩
  · have := SymplecticTransfer.E5.avg_fin (ArchimedeanMaximalCompactGL K m).subtype (f := f) (fun x => hf.1.1.comp (continuous_const.mul continuous_subtype_val)) hα lf
    rw [ef, IsMaximalCompactFinite, IsRightTranslationFinite, Set.image_eq_range]
    exact this
  · rw [ArchimedeanHeightBounds.jac_rk hf.1.1 hJ km (ki r'), rk]
    exact hi
end FontaineMazurTheory.J
