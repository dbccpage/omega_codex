import Gln.AutomorphicForms.GeneralLinear.SphericalZetaIntegral.TamagawaSum
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FactorisableVectors
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.PrescribedWhittakerWeight
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.HaarMeasureAtInfinity
import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.WhittakerUniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.SphericalZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

def SphericalGodementJacquetIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] (N : ℕ) (v : Pl k) ϖ (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (r : ℕ) (φ : G k N → ℂ) (β : Multiset ℂ), 0 < N → Unif v ϖ → HasModerateGrowthOfOrder r φ → Sat v φ β → (0 : ℂ) ∉ β → ∃ (vol σ : ℝ), 0 < vol ∧
  ∀ s : ℂ, σ < s.re → ∀ g, eulerFactorPolynomial β (qs v s) * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (fun x => if ∀ a b, ‖x a b‖ ≤ 1 then 1 else 0) φ s g = vol * φ g
def UnramifiedEigenformOrderedSatake : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (e : Form k) (β : Multiset ℂ), Eigen e → Sat v e.φ β → ∃ α : List ℂ, HasIwahoriExponents v e α ∧ (α : Multiset ℂ) = β

end GeneralLinearForms.SphericalZetaIntegral
