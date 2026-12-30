import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.WordsSymbolsDigits

namespace PadicSections
namespace B

def RankThreeCocycleTheorem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (w₁ r v j i i₁ wmax : ℕ) (Λ : WeightedWordData p w₁),
    (∀ e, Λ.wt e ≤ wmax) → v = w₁ + j → r + j + 1 ≤ w₁ → 3 * i + 1 ≤ r → i + i₁ + 1 ≤ r →
    ∀ (F : Type) [Group F] (Φ : WordSymbolFiltration Λ r F) (δ : WordDerivationPair Λ r), CConst δ i i₁ →
    ∀ (G : Type) [Group G] (α : G →* MulAut F), Nonempty (PencilAction Φ δ v j G α) →
    ∀ c : G → F, IsCocycle α c → (∀ m, Covers α c (p ^ r) (Φ.S m)) →
    (∀ g, c g ∈ Φ.S (v + r + wmax)) → ∀ m, ∃ f, ∀ g, tw α c f g ∈ Φ.S m

end B
end PadicSections
