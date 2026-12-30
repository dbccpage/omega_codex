import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.LandauLemma
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.FinitePart
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.MellinRatioBound
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.ArchimedeanQuotient
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ZetaIntegralConvergence₂
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory.LocalIntegrandEulerProduct (DetNormPower₂ localFactor_aestronglyMeasurable finite_mulSupport_cp_of_aeS IsEulerConstant)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem localRankinSelbergIntegrand_ne {W : ∀ v : Pl K, GLv (Fin n) v → ℂ} (h : ∀ v, EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) 0 v ≠ 0) (s : ℂ) (v : Pl K) :
    EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) s v ≠ 0 := fun z => h v (funext fun g => by
  have := congrFun z g
  rw [localRankinSelbergIntegrand_scale] at this
  exact (mul_eq_zero.1 this).resolve_right (detNormPower_ne_zero s v g))

theorem isNonnegReal_fA_ofReal (w : ArchimedeanGL₃ K n → ℂ) {a : ArchimedeanRowVector K (Fin n) → ℂ} (ha : ∀ y, IsNonnegReal (a y)) (t : ℝ) (x : ArchimedeanGL₃ K n) :
    IsNonnegReal (fA w a 1 (t : ℂ) x) := by
  rw [fA_eq_fA_zero_mul_cpow]
  refine (isNonnegReal_fA_zero w ha x).mul ⟨adI x ^ t, (Real.rpow_pos_of_pos (LocalIntegrandEulerProduct.archimedeanAbsDet_pos x) t).le, ?_⟩
  rw [Complex.ofReal_cpow (LocalIntegrandEulerProduct.archimedeanAbsDet_pos x).le]

theorem isNonnegReal_localRankinSelbergIntegrand_t (W : ∀ v : Pl K, GLv (Fin n) v → ℂ) (t : ℝ) (v : Pl K) (g : GLv (Fin n) v) :
    IsNonnegReal (EqualRankIntegral.LocalRankinSelbergIntegrand W (ConjWhittakerFamily W) (oneΦ K n) (t : ℂ) v g) := by
  rw [localRankinSelbergIntegrand_scale]; exact (isNonnegReal_localRankinSelbergIntegrand W v g).mul (HeckeEigenvalueBound.ennnorm_detNormPower_real t v g)

theorem integral_eq_ofReal_integral_norm_of_isNonnegReal {X : Type*} [MeasurableSpace X] {m : Measure X} {F : X → ℂ} (h : ∀ x, IsNonnegReal (F x)) :
    ∫ x, F x ∂m = ((∫ x, ‖F x‖ ∂m : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (Eventually.of_forall fun x => ((h x).norm).symm)

end RankinSelbergTheory.ZetaIntegralConvergence₂
