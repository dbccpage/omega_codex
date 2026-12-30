import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.AnalysisAtInfinity

namespace FormsAsCovers.Summit.Exact
open Grand.Limit (Divisors units)
variable {P : Type} [Divisors P]

structure IsPlaceComparison (z b e w : P → ℝ) (Θ : Tests.Poly P) (r : P → P → Prop) (η : ℝ) : Prop where
  tube : ∃ C, ∀ p q, r p q ∨ r q p → w p ≠ 0 → e p ≤ e q + C * z p + b p
  weight {p q} : r p q → 0 < e p → 0 < e q → |w p - w q| ≤ η
  form {u} : u ∈ Θ.vars → ∃ v ∈ units P, ∀ p q, r p q → 0 < e p → 0 < e q → |u p - u q - v p| ≤ η * z p
  both : ∃ C, ∀ p q, r p q ∨ r q p → w p ≠ 0 ∨ w q ≠ 0 → 0 < e p → e p ≤ e q + C * z p + b p

def Takes {n} [Grand.HasField n] (pr : P → Graph.Pair n) (g : GL (Fin n) Grand.𝔸) (p q : P) : Prop := (pr q).chain = g • (pr p).chain ∧ (pr q).det = (pr p).det

def TubeFamily.Drift {n N : ℕ} [Grand.HasField n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld n))] [NeZero n] {pr : P → Graph.Pair n} {ε} (A : TubeFamily N pr ε) : Prop :=
  ∀ f i, ∀ η > 0, ∀ᶠ g in nhds 1, g ∈ Grand.linearGL n →
    IsPlaceComparison (fun p => (pr p).chain.z) (fun p => (pr p).chain.zp A.d₀) ((A.patches f).e i) ((A.patches f).w i) ((A.patches f).Θ i) (Takes pr g) η

end FormsAsCovers.Summit.Exact
