import Mathlib
import Gln.Functoriality.SmallRank.Statements.MaassForms.Classical
open Filter Topology
namespace ArtinSatoTate
def SatoTate : Prop := ∀ (N : ℕ) (lam : ℂ) (f : UpperHalfPlane → ℂ) (a : ℕ → ℂ), N ≠ 0 →
  MaassForm.IsMaassCuspFormGamma0 N 1 lam f → lam ≠ 1 / 4 →
  (∀ (p : ℕ) (hp : p.Prime), ¬ p ∣ N → ∀ z, MaassForm.hecke (1 : DirichletCharacter ℂ N) p hp.pos f z = a p * f z) →
  (∀ (M : ℕ) (ψ : DirichletCharacter ℂ M), M ≠ 0 → ψ ≠ 1 → {p : ℕ | p.Prime ∧ ψ p * a p ≠ a p}.Infinite) →
  ∀ α β : ℝ, -2 ≤ α → α ≤ β → β ≤ 2 →
    Tendsto (fun X : ℕ => ({p : ℕ | p ≤ X ∧ p.Prime ∧ ∃ x ∈ Set.Icc α β, a p = (x : ℝ)}.ncard : ℝ) /
      Nat.primeCounting X) atTop (𝓝 (∫ x in α..β, 1 / (2 * Real.pi) * √(4 - x ^ 2)))
end ArtinSatoTate
