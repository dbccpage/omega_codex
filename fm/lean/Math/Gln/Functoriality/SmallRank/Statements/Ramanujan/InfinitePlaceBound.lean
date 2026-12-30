import Gln.Functoriality.SmallRank.Statements.Ramanujan.Temperedness
open NumberField
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
def BoundInf : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, 2 ≤ f.n → ∀ (τ : F →+* ℂ) l l', HasInfinitesimalCharacter τ f.φ l →
  HasInfinitesimalCharacter (ComplexEmbedding.conjugate τ) f.φ l' → (∀ z ∈ l + l', |z.re| < 1 / 2) → ∀ z ∈ l, |z.re| ≤ 1 / 2 - 1 / (2 * (f.n / 2 : ℕ))
def InfinitePlaceBoundTowardRamanujan : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, 2 ≤ f.n → ∀ (τ : F →+* ℂ) l l', HasInfinitesimalCharacter τ f.φ l →
  HasInfinitesimalCharacter (ComplexEmbedding.conjugate τ) f.φ l' → ∃ M : Multiset (ℂ × ℂ), M.map Prod.fst = l ∧ M.map Prod.snd = l' ∧
    ∀ p ∈ M, (∃ m : ℤ, p.1 - p.2 = m) ∧ |(p.1 + p.2).re| / 2 ≤ 1 / 2 - 1 / (2 * (f.n / 2 : ℕ))
end CyclicBaseChange
