import Gln.AutomorphicForms.GeneralLinear.Background.SatakeExponents

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.DirichletMeans
open GeneralLinearForms.SatakeSystemBackground

section
variable {k : Type} [Field k] [NumberField k] (S : Finset (Pl k)) (a b : Pl k → Multiset ℂ)
def Cont (H : ℂ → ℂ) (u : ℝ) (m : ℕ) : Prop := m ≤ 1 ∧ DifferentiableOn ℂ H {s | 0 < s.re} ∧
  IsEuler S (fun v => eulerFactorPolynomial (ten (a v) (b v))) fun s => H s / (s - 1 - u * I) ^ m
def Pole (u : ℝ) (m : ℕ) : Prop := (m = 1 → ∀ v ∉ S, b v = ((a v).map conj).map (· * qs v (-(u * I)))) ∧
  ((∀ v ∉ S, b v = (a v).map conj) → m = 1 ∧ u = 0)
end

end GeneralLinearForms.DirichletMeans
