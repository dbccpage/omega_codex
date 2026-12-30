import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ClassPreservation.EmbeddingContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.InvariantSpace
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.FiniteSums

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealClassPreservation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (cw IGc_iff_integrable_cw continuous_weighted)
open GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace (cont_uni)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (F : GL (Fin n) 𝕜 → ℂ)

abbrev la : Measure (GL (Fin n) 𝕜) := GeneralLinearForms.Proofs₂.SmoothVectorIntegrals.lam μ

theorem left (w : G k n → ℂ) (a : G k n) (c : ℂ) (h : ∀ g, w (a * g) = c * w g) (g : G k n) :
    cJ μ A i F w (a * g) = c * cJ μ A i F w g := by
  rw [placeConvolution_eq_integral_groupMeasure, placeConvolution_eq_integral_groupMeasure, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [mul_assoc a, h]; ring

theorem right (hF : FiniteAndInfiniteElementsCommute) (w : G k n → ℂ) (y : G k n) (hy : glInfiniteComponent y = 1) (g : G k n) :
    cJ μ A i F w (g * y) = ∫ h, cw F h * w (g * jA A i h * y) ∂la μ := by
  rw [placeConvolution_eq_integral_groupMeasure]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e : y * jA A i x = jA A i x * y := hF k n y (A.infinitePlaceEmbedding₃ i x) hy
  simp only [mul_assoc, e]

variable {μ A i F}
variable (hcm : AdelicAnalysis.AdelicGLComponentProperties k n) (hI : Integrable (cw F) (la μ)) {w : G k n → ℂ} (hw : Continuous w) {C : ℝ} (hC : ∀ g, ‖w g‖ ≤ C)
include hcm hI hw hC

theorem J_cont : Continuous (cJ μ A i F w) := by
  have h := cont_par (X := G k n) (la μ) hI (K := fun g h => w (g * jA A i h))
    (hw.comp (continuous_fst.mul ((archEmbedding_continuous hcm A i).comp continuous_snd))) (fun g h => hC _)
  refine h.congr fun g => (placeConvolution_eq_integral_groupMeasure μ A i F w g).symm

theorem J_bd (g : G k n) : ‖cJ μ A i F w g‖ ≤ (∫ h, ‖cw F h‖ ∂la μ) * C := by
  rw [placeConvolution_eq_integral_groupMeasure]; exact bd_par _ hI fun _ => hC _

theorem J_int (g y : G k n) : Integrable (fun h => cw F h * w (g * jA A i h * y)) (la μ) :=
  int_par _ hI (hw.comp ((continuous_const.mul (archEmbedding_continuous hcm A i)).mul continuous_const)) fun h => hC _

theorem J_avg [μ.IsAddHaarMeasure] {κ : Type} [Fintype κ] (hav : AdelicAnalysis.AdelicAverageProperties k κ) (uni : (κ → Ad k) → G k n) (cont_uni : Continuous uni) (g : G k n)
    (h0 : ∀ g, avg (fun x : κ → Ad k => w (uni x * g)) = 0) :
    avg (fun x : κ → Ad k => cJ μ A i F w (uni x * g)) = 0 := by
  have := sigmaFinite_groupMeasure₂ (n := n) μ
  have := hav.prob
  unfold avg at h0 ⊢
  simp only [placeConvolution_eq_integral_groupMeasure]
  rw [swap_par (la μ) hI _ (K := fun x h => w (uni x * g * jA A i h))
    (hw.comp (((cont_uni.comp continuous_fst).mul continuous_const).mul ((archEmbedding_continuous hcm A i).comp continuous_snd))) (fun x h => hC _)]
  simp only [mul_assoc, h0, mul_zero, integral_zero]

theorem J_sat (hF : FiniteAndInfiniteElementsCommute) (hcos : St_cos) (v : Pl k) (a : Multiset ℂ) (hs : Sat v w a) : Sat v (cJ μ A i F w) a := by
  refine ⟨hs.1, fun x hx g => ?_, fun ϖ hϖ j hj g => ?_⟩
  · rw [right μ A i F hF w _ (hcm.jF v x).1, placeConvolution_eq_integral_groupMeasure]
    simp only [hs.2.1 x hx]
  · have hf := GeneralLinearForms.Proofs₂.PureFormTranslates.orbit_fin hcos v j ϖ hϖ hj
    have e : ∀ (φ : G k n → ℂ) g, hecke v (blockScalarDiagonal j ϖ) φ g = ∑ h ∈ hf.toFinset, φ (g * finitePlaceEmbedding v h.out) := fun φ g =>
      finsum_mem_eq_finite_toFinset_sum _ _
    rw [e]
    simp only [right μ A i F hF w _ (hcm.jF v _).1]
    rw [← integral_finsetSum _ fun h _ => J_int hcm hI hw hC g _, placeConvolution_eq_integral_groupMeasure, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only []
    rw [← Finset.mul_sum, ← e, hs.2.2 ϖ hϖ j hj]; ring

end GeneralLinearForms.Proofs₂.RealClassPreservation
