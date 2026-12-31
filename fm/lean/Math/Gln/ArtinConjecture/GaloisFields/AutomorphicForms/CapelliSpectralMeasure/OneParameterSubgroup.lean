import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.EmbeddingContinuity
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.Main
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

def ArchimedeanOneParameterSubgroup (a : LieAlgebraBasisIndex k r) (t : ℝ) : RamanujanSelberg.G k r := complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit

lemma continuous_Eo (a : LieAlgebraBasisIndex k r) : Continuous (ArchimedeanOneParameterSubgroup a) := (continuous_archimedeanEmbedding₆ a.1).comp (cont_E a.X)

lemma Eo_add_eq_mul (a : LieAlgebraBasisIndex k r) (s t : ℝ) : ArchimedeanOneParameterSubgroup a (s + t) = ArchimedeanOneParameterSubgroup a s * ArchimedeanOneParameterSubgroup a t := by
  unfold ArchimedeanOneParameterSubgroup; rw [E_add, map_mul]

lemma Eo_zero_eq_one (a : LieAlgebraBasisIndex k r) : ArchimedeanOneParameterSubgroup a 0 = 1 := by
  unfold ArchimedeanOneParameterSubgroup
  have : (Matrix.isUnit_exp (((0 : ℝ) : ℂ) • a.X)).unit = 1 := by
    apply Units.ext; show NormedSpace.exp (((0 : ℝ) : ℂ) • a.X) = 1; simp
  rw [this, map_one]

lemma Eo_mul_Eo_neg (a : LieAlgebraBasisIndex k r) (t : ℝ) : ArchimedeanOneParameterSubgroup a t * ArchimedeanOneParameterSubgroup a (-t) = 1 := by
  rw [← Eo_add_eq_mul, add_neg_cancel, Eo_zero_eq_one]

lemma hasDerivAt_archimedeanOneParameterSubgroup (a : LieAlgebraBasisIndex k r) (φ : RamanujanSelberg.G k r → ℂ) (hφ : ∀ y, DifferentiableAt ℝ (fun s : ℝ => φ (y * ArchimedeanOneParameterSubgroup a s)) 0)
    (x : RamanujanSelberg.G k r) (t : ℝ) : HasDerivAt (fun s : ℝ => φ (x * ArchimedeanOneParameterSubgroup a s)) (der [a] φ (x * ArchimedeanOneParameterSubgroup a t)) t := by
  have h0 := (hφ (x * ArchimedeanOneParameterSubgroup a t)).hasDerivAt
  have h0' : HasDerivAt (fun s : ℝ => φ (x * ArchimedeanOneParameterSubgroup a t * ArchimedeanOneParameterSubgroup a s)) (der [a] φ (x * ArchimedeanOneParameterSubgroup a t)) (t - t) := by
    rw [sub_self]; exact h0
  have h1 := h0'.comp_sub_const t t
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  show φ (x * ArchimedeanOneParameterSubgroup a s) = φ (x * ArchimedeanOneParameterSubgroup a t * ArchimedeanOneParameterSubgroup a (s - t))
  rw [mul_assoc, ← Eo_add_eq_mul, add_sub_cancel]

lemma der1_zero (a : LieAlgebraBasisIndex k r) (φ : RamanujanSelberg.G k r → ℂ) (y : RamanujanSelberg.G k r) (hy : y ∉ tsupport φ) : der [a] φ y = 0 := by
  show deriv (fun s : ℝ => φ (y * ArchimedeanOneParameterSubgroup a s)) 0 = 0
  have hev : (fun s : ℝ => φ (y * ArchimedeanOneParameterSubgroup a s)) =ᶠ[𝓝 0] fun _ => 0 := by
    have hc : Continuous fun s : ℝ => y * ArchimedeanOneParameterSubgroup a s := continuous_const.mul (continuous_Eo a)
    have ho : IsOpen ((fun s : ℝ => y * ArchimedeanOneParameterSubgroup a s) ⁻¹' (tsupport φ)ᶜ) := (isClosed_tsupport φ).isOpen_compl.preimage hc
    have hm : (0 : ℝ) ∈ (fun s : ℝ => y * ArchimedeanOneParameterSubgroup a s) ⁻¹' (tsupport φ)ᶜ := by
      simp only [Set.mem_preimage, Eo_zero_eq_one, mul_one]; exact hy
    filter_upwards [ho.mem_nhds hm] with s hs
    exact image_eq_zero_of_notMem_tsupport hs
  rw [hev.deriv_eq]; simp

end ArtinGaloisProofs.CapelliSmoothing
