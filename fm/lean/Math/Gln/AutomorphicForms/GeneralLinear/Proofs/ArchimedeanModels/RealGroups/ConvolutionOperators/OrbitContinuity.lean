import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ConvolutionOperators.ProductOfPlaces
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.CoefficientFubini

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionIntegralFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

def ga (β : Mx n 𝕜 → ℝ) (x : Mx n 𝕜) : ℝ := β x / md (of x).det ^ n
def al (A : UniformInfinitePlaces k 𝕜 ι) (β : ι → Mx n 𝕜 → ℝ) (m : Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k)) : ℝ := ∏ i, ga (β i) ((L A).symm m i)
def ProductSupportImage (A : UniformInfinitePlaces k 𝕜 ι) (β : ι → Mx n 𝕜 → ℝ) : Set (Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k)) := L A '' Set.pi Set.univ fun i => tsupport (β i)

theorem tsupport_ofReal_comp (β : Mx n 𝕜 → ℝ) : tsupport (fun x => (β x : ℂ)) = tsupport β := by
  unfold tsupport; congr 1; ext x; simp

theorem contDiff_det_of : ContDiff ℝ (⊤ : ℕ∞) (fun x : Mx n 𝕜 => (Matrix.of x).det) := by
  simp only [Matrix.det_apply, Matrix.of_apply]
  refine ContDiff.sum fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact contDiff_const.mul (contDiff_prod fun i _ => contDiff_apply_apply ℝ 𝕜 (σ i) i)

theorem contDiff_ga (β : Mx n 𝕜 → ℝ) (hβ : ContDiff ℝ (⊤ : ℕ∞) β) (hs : tsupport β ⊆ {x | IsUnit (of x)}) : ContDiff ℝ (⊤ : ℕ∞) (ga β) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : IsUnit (of x)
  · have hd : (of x).det ≠ 0 := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hx; exact hx
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Mx n 𝕜 => ‖(of x).det‖) x :=
      ContDiffAt.comp x (contDiffAt_norm 𝕜 hd) contDiff_det_of.contDiffAt
    unfold ga md
    refine hβ.contDiffAt.div ((h1.pow _).pow _) ?_
    exact pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.2 hd))
  · have h0 : x ∉ tsupport β := fun h => hx (hs h)
    rw [notMem_tsupport_iff_eventuallyEq] at h0
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h0] with y hy
    simp only [ga, hy]; simp

theorem contDiff_al (A : UniformInfinitePlaces k 𝕜 ι) (β : ι → Mx n 𝕜 → ℝ) (hβ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (β i)) (hs : ∀ i, tsupport (β i) ⊆ {x | IsUnit (of x)}) :
    ContDiff ℝ (⊤ : ℕ∞) (al A β) := by
  unfold al
  exact contDiff_prod fun i _ => (contDiff_ga (β i) (hβ i) (hs i)).comp ((contDiff_apply ℝ (Mx n 𝕜) i).comp (L A).symm.contDiff)

theorem productKernel_eq_zero_of_notMem (A : UniformInfinitePlaces k 𝕜 ι) (β : ι → Mx n 𝕜 → ℝ) (m : Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k)) (hm : m ∉ ProductSupportImage A β) : al A β m = 0 := by
  have : ∃ i, (L A).symm m i ∉ tsupport (β i) := by
    by_contra hc
    push Not at hc
    exact hm ⟨(L A).symm m, fun i _ => hc i, (L A).apply_symm_apply m⟩
  obtain ⟨i, hi⟩ := this
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [ga, image_eq_zero_of_notMem_tsupport hi]

theorem isCompact_productSupportImage (A : UniformInfinitePlaces k 𝕜 ι) (β : ι → Mx n 𝕜 → ℝ) (hc : ∀ i, HasCompactSupport (β i)) : IsCompact (ProductSupportImage A β) :=
  (isCompact_univ_pi fun i => hc i).image (L A).continuous

theorem KK_subset_isUnit (A : UniformInfinitePlaces k 𝕜 ι) (β : ι → Mx n 𝕜 → ℝ) (hs : ∀ i, tsupport (β i) ⊆ {x | IsUnit (of x)}) : ProductSupportImage A β ⊆ {m | IsUnit m} := by
  rintro _ ⟨x, hx, rfl⟩
  exact (unit_L A x).2 fun i => hs i (hx i trivial)

theorem tsupport_al_subset_KK (A : UniformInfinitePlaces k 𝕜 ι) (β : ι → Mx n 𝕜 → ℝ) (hc : ∀ i, HasCompactSupport (β i)) : tsupport (al A β) ⊆ ProductSupportImage A β := by
  refine closure_minimal (fun m hm => ?_) (isCompact_productSupportImage A β hc).isClosed
  by_contra h
  exact hm (productKernel_eq_zero_of_notMem A β m h)

theorem orb_val (v : AdelicBoundedContinuous k n) (u : GL (Fin n) (RankinSelbergDefinitions.EE k)) (g : G k n) : RankinSelbergDefinitions.orb v u.val g = v (g * jE u) := by
  unfold RankinSelbergDefinitions.orb
  rw [dif_pos u.isUnit, IsUnit.unit_of_val_units]
  rfl

theorem F_cont (α : Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k) → ℝ) (hα : Continuous α) (hs : tsupport α ⊆ {m | IsUnit m}) (v : AdelicBoundedContinuous k n) (g : G k n) :
    Continuous fun m => (α m : ℂ) * RankinSelbergDefinitions.orb v m g := by
  rw [continuous_iff_continuousAt]
  intro m
  by_cases hm : IsUnit m
  · obtain ⟨u, rfl⟩ := hm
    refine (continuous_ofReal.comp hα).continuousAt.mul ?_
    have oe : Topology.IsOpenEmbedding (Units.val : GL (Fin n) (RankinSelbergDefinitions.EE k) → Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k)) := Units.isOpenEmbedding_val
    rw [← oe.continuousAt_iff]
    have : ((fun m => RankinSelbergDefinitions.orb v m g) ∘ (Units.val : GL (Fin n) (RankinSelbergDefinitions.EE k) → _)) = fun u => v (g * jE u) := by
      funext u; exact orb_val v u g
    rw [this]
    exact (v.continuous.comp (continuous_const.mul (GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.cont_emb infiniteInclusion GeneralLinearForms.Proofs₂.AdeleNormBasics.continuous_einf))).continuousAt
  · have h0 : m ∉ tsupport α := fun h => hm (hs h)
    rw [notMem_tsupport_iff_eventuallyEq] at h0
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [h0] with y hy
    simp [hy]

end GeneralLinearForms.Proofs₂.ConvolutionIntegralFormula
