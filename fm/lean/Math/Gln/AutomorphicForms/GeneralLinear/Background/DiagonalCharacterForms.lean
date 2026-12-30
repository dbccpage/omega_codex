import Gln.AutomorphicForms.GeneralLinear.Background.FinitePlaceExponents

open NumberField IsDedekindDomain Filter RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.SatakeSystemBackground

section
variable {F : Type} [Field F] [NumberField F] (v : Pl F)
def HasDiagonalCharacterExponents (f : Form F) (r : ℕ) (ξ : ℕ → (v.adicCompletion F)ˣ →* ℂˣ) (α : List ℂ) : Prop := 0 < r ∧ α.length = f.n ∧ 0 ∉ α ∧ ∃ g : Form F, (∀ᶠ w in cofinite, ∃ a, Sat w f.φ a ∧ Sat w g.φ a) ∧
  (∀ x ∈ KO v g.n, ∀ d : Fin g.n → (v.adicCompletion F)ˣ, (∀ a, x.val a a = d a) → (∀ a b, b < a → Valued.v (x.val a b) ≤ WithZero.exp (-(r : ℤ))) →
    ∀ y, g.φ (y * finitePlaceEmbedding v x) = (∏ a : Fin g.n, ξ a (d a) : ℂˣ) * g.φ y) ∧
  ∀ i, 0 < i → i ≤ g.n → IsUOperatorEigenfunction v i g.φ ((√(q v) ^ (i * (g.n - i)) : ℝ) * (α.take i).prod)
end

end GeneralLinearForms.SatakeSystemBackground
