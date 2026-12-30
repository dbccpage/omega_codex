import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.WordsSymbolsDigits

namespace PadicSections
namespace B

def PrimePowSmulWeightShift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {E : Type} (wt : E → ℕ) (n k : ℕ) (f : WordCombination₃ E),
    (p : ℤ) ^ k • f ∈ Fil p wt (n + k) ↔ f ∈ Fil p wt n

def BracketRaisesWeight : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (w₁ : ℕ) (Λ : WeightedWordData p w₁) (u : Fin 3 → ℤ) (n : ℕ),
    ∀ f ∈ Fil p Λ.wt n, wordBracket₂ Λ.x u f ∈ Fil p Λ.wt (n + w₁)

def BracketWeightStrict : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (w₁ : ℕ) (Λ : WeightedWordData p w₁) (u : Fin 3 → ℤ) (k : Fin 3),
    ¬ (p : ℤ) ∣ u k → ∀ n, ∀ f ∈ Λ.P, (p : ℤ) ^ (n + 1 - w₁) ∣ f [Λ.x k] → f ∈ Fil p Λ.wt n →
    wordBracket₂ Λ.x u f ∈ Fil p Λ.wt (n + w₁ + 1) → f ∈ Fil p Λ.wt (n + 1)

def TestLeadingPartWeightBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (w₁ r v j i i₁ : ℕ) (Λ : WeightedWordData p w₁) (δ : WordDerivationPair Λ r),
    CConst δ i i₁ → v = w₁ + j → i + 1 ≤ r → ∀ (u : Fin 3 → ℤ) (a : Fin 2 → ℤ), Prim p u →
    ¬ (p : ℤ) ∣ a 0 → ∀ m, ∀ f ∈ Λ.P, f ∈ Fil p Λ.wt m →
    δ.D v j u a f ∈ Fil p Λ.wt (m + v + i + 1) → f ∈ Fil p Λ.wt (m + 1)

def CG_hom : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (w₁ r v j : ℕ) (Λ : WeightedWordData p w₁) (F : Type) [Group F]
    (Φ : WordSymbolFiltration Λ r F) (δ : WordDerivationPair Λ r) (G : Type) [Group G] (α : G →* MulAut F),
    PencilAction Φ δ v j G α → r ≤ v → ∀ c : G → F, IsCocycle α c → ∀ N, w₁ ≤ N →
    (∀ g, c g ∈ Φ.S N) → ∀ g h,
      Φ.sg N (c (g * h)) - (Φ.sg N (c g) + Φ.sg N (c h)) ∈ Fil p Λ.wt (N + r)

end B
end PadicSections
