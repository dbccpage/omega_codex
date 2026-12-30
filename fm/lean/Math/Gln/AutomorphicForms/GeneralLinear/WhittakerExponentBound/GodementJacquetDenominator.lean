import Gln.AutomorphicForms.GeneralLinear.WhittakerRays.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.WhittakerExponentBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def GodementJacquetDenominatorExists : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (ι : v.adicCompletion k →ₙ+* Ad k),
  (∀ n, (emb ι : GL (Fin n) _ →* G k n) = finitePlaceEmbedding v) → ∃ L : Form k → ℂ → ℂ, GJa μ (TsF _) ι L ∧ ∀ f s, Eigen f → L f s = 0 → Ray v f (qs v s)⁻¹
def St_eFm : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (v : Pl k) [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (n : ℕ) (a : Sys k) (α : ℂ) (S : Finset (Pl k))
  (Φ : G k n → ℂ) (r : ℕ) (M : (Ad k)ˣ) (σ : ℝ) (s₀ : ℂ), ∀ Ψ ∈ TsF (v.adicCompletion k) n, Φ ≠ 0 → HasModerateGrowthOfOrder r Φ → IsInvariantRationalUnipotentFromRow n Φ → Lev {v} M Φ → (∀ u ∉ S, Sat u Φ (a u)) →
  (∀ s : ℂ, σ < s.re → ∀ g, (1 - α * qs v s) * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ Φ s g = Φ g) → α * qs v s₀ = 1 →
  ∃ 𝒜 : Submodule ℂ (G k n → ℂ), ModerateFormSpace μ (KO v) (TsF _) (finitePlaceEmbedding v) (insert v S) a s₀ 1 (fun _ => 1) 𝒜 ∧ ∀ Φ' ∈ 𝒜, IsInvariantRationalUnipotentFromRow n Φ'

end GeneralLinearForms.WhittakerExponentBound
