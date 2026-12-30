import Gln.AutomorphicForms.GeneralLinear.Background.ClassicalMaassForms

open NumberField Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.ClassicalForms
open GeneralLinearForms.SatakeSystemBackground

def LastCl1 : Prop := ∀ (n N : ℕ) (χ : DirichletCharacter ℂ N) (l : Multiset ℂ) (φ : GL (Fin (n + 1)) ℝ → ℂ), IsMaassCuspFormGammaZero χ l φ → ∃ (f : Form ℚ) (S : Finset (Pl ℚ)) (a : Pl ℚ → Multiset ℂ),
  f.n = n + 1 ∧ (∀ v, v ∈ S ↔ (N : 𝓞 ℚ) ∈ v.asIdeal) ∧ Par f S a ∧ (∀ τ, FixedBySpecialOrthogonalAt τ f ∧ HasInfinitesimalCharacter τ f.φ l) ∧
  (∀ m c (δ : ℝ), HeckeEigen χ m φ c → (∀ v ∉ S, ∀ z ∈ a v, ht v z ≤ δ) → ‖c‖ ≤ dn (n + 1) m * (m : ℝ) ^ δ) ∧
  ∀ (p : ℕ) (c : ℕ → ℂ), p.Prime → (∀ k, HeckeEigen χ (p ^ k) φ (c k)) → ∃ v ∉ S, q v = p ∧ IsInverseEulerSeries c ((a v).map fun z => χ p * conj z)
def ClRamOf (P : Prop) (H : ℕ → Multiset ℂ → Prop) : Prop := P → ∀ (n N : ℕ) (χ : DirichletCharacter ℂ N) (l : Multiset ℂ) (φ : GL (Fin (n + 1)) ℝ → ℂ) (m : ℕ) (c : ℂ), IsMaassCuspFormGammaZero χ l φ → H (n + 1) l → HeckeEigen χ m φ c → ‖c‖ ≤ dn (n + 1) m

end GeneralLinearForms.ClassicalForms
