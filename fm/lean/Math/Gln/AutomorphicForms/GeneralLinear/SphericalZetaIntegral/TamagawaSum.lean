import Gln.AutomorphicForms.GeneralLinear.SphericalZetaIntegral.CompleteSymmetricFunctions
import Gln.AutomorphicForms.GeneralLinear.MatrixZetaIntegrals.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.SphericalZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

def hZ (b : Multiset ℂ) (t : ℤ) : ℂ := if 0 ≤ t then hs (fun i => b.esymm i) b.card t.toNat else 0

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def TamagawaSumSpherical : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (N : ℕ) ϖ (a : Multiset ℂ) (W : GL (Fin N) (v.adicCompletion k) → ℂ), Unif v ϖ → a.card = N → a.prod ≠ 0 → SpinorDefinitions.Sph ϖ a W → ∀ (j : ℕ) g,
  ∑ᶠ x ∈ {x : GL (Fin N) (v.adicCompletion k) ⧸ KO v N | MatrixZetaIntegrals.Inv x.out ∧ SpinorDefinitions.od (GeneralLinearGroup.det x.out).val = j}, W (g * x.out) = (√(q v) : ℂ) ^ (j * (N - 1)) * hZ a j * W g

end GeneralLinearForms.SphericalZetaIntegral
