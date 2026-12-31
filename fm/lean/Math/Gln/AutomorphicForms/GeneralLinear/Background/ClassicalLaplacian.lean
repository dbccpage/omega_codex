import Gln.AutomorphicForms.GeneralLinear.Background.ClassicalMaassForms

open NumberField Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.ClassicalForms
open GeneralLinearForms.SatakeSystemBackground

def laplaceEigenvalue (n : ℕ) (l : Multiset ℂ) : ℂ := ((n : ℂ) ^ 3 - n) / 24 - (l.map (· ^ 2)).sum / 2
def LastLap : Prop := ∀ (n N : ℕ) c (φ : GL (Fin n) ℝ → ℂ), LapFn N c φ → ∃ (N' : ℕ) (l : Multiset ℂ) (φ' : GL (Fin n) ℝ → ℂ), MaassFn N' l φ' ∧ c = laplaceEigenvalue n l
def LapOf (P : Prop) (Q : ℕ → ℝ → Prop) : Prop := P → ∀ (n N : ℕ) c (φ : GL (Fin n) ℝ → ℂ), LapFn N c φ → ∃ x : ℝ, c = x ∧ Q n x
def LapGe (P : Prop) (H : ℕ → Prop) : Prop := LapOf P fun n x => H n → ((n : ℝ) ^ 3 - n) / 24 ≤ x

end GeneralLinearForms.ClassicalForms
