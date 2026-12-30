import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.ThreeStages

namespace PadicSections
namespace B

noncomputable def lead {E : Type} (p : ℕ) (wt : E → ℕ) (n : ℕ) (f : WordCombination₃ E) : WdP p E :=
  f.sum fun l c => if wordWeight wt l ≤ n then Finsupp.single l ((c / (p : ℤ) ^ (n - wordWeight wt l) : ℤ) : ZMod p)
    else 0

def HighIn {E : Type} (p : ℕ) (wt : E → ℕ) (d n : ℕ) (f : WordCombination₃ E) : Prop :=
  ∀ d', d ≤ d' → prj d' f ∈ Fil p wt n

def LeadingClassProperties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (w₁ : ℕ) (Λ : WeightedWordData p w₁) (n : ℕ),
    (∀ f ∈ Fil p Λ.wt n, lead p Λ.wt n f = 0 ↔ f ∈ Fil p Λ.wt (n + 1)) ∧
    (∀ f ∈ Fil p Λ.wt n, ∀ f' ∈ Fil p Λ.wt n,
      lead p Λ.wt n (f + f') = lead p Λ.wt n f + lead p Λ.wt n f') ∧
    (∀ (u : Fin 3 → ℤ), ∀ f ∈ Fil p Λ.wt n, lead p Λ.wt (n + w₁) (wordBracket₂ Λ.x u f) =
      wordBracket₂ Λ.x (fun k => (u k : ZMod p)) (lead p Λ.wt n f)) ∧
    (∀ k, ∀ f ∈ Fil p Λ.wt n, lead p Λ.wt (n + k) ((p : ℤ) ^ k • f) = lead p Λ.wt n f) ∧
    (∀ d, ∀ f ∈ Λ.P, Homog d f → f ∈ Fil p Λ.wt n →
      ∃ f' ∈ Λ.P, Homog d f' ∧ lead p Λ.wt n f = red p f')

def OneDigitBracketLinear : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (w₁ : ℕ) (Λ : WeightedWordData p w₁) (G : Type) [Group G]
    (ub : G → Fin 3 → ZMod p) (Tst : G → Prop) (θ : G → WdP p Λ.E) (fw : G → WordCombination₃ Λ.E) (d : ℕ),
    2 ≤ d → (∀ g h, ub (g * h) = ub g + ub h) → (∀ g h, θ (g * h) = θ g + θ h) →
    (∀ g, Tst g → ub g ≠ 0) →
    (∀ u₀, u₀ ≠ 0 → ∀ g₀, ub g₀ = 0 → ∃ g, ub g = u₀ ∧ Tst g ∧ Tst (g * g₀)) →
    (∀ g, Tst g → fw g ∈ Λ.P ∧ Homog (d - 1) (fw g) ∧ θ g = wordBracket₂ Λ.x (ub g) (red p (fw g))) →
    ∃ g₁, Tst g₁ ∧ ub g₁ = Pi.single 0 1 ∧ ∃ c : ZMod p, (3 ≤ d → c = 0) ∧
      ∀ g, θ g = wordBracket₂ Λ.x (ub g) (red p (fw g₁) + c • vec Λ.x (Pi.single 0 (1 : ZMod p)))

def DerivationAdditiveModRaising : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (w₁ r v j : ℕ) (Λ : WeightedWordData p w₁) (F : Type) [Group F]
    (Φ : WordSymbolFiltration Λ r F) (δ : WordDerivationPair Λ r) (G : Type) [Group G] (α : G →* MulAut F)
    (s : PencilAction Φ δ v j G α), v = w₁ + j → ∀ g h n, ∀ y ∈ Fil p Λ.wt n,
    δ.D v j (s.u (g * h)) (s.a (g * h)) y -
      (δ.D v j (s.u g) (s.a g) y + δ.D v j (s.u h) (s.a h) y) ∈ Fil p Λ.wt (n + v + r)

def SmallElementsTrivialSymbol : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (w₁ r v j i i₁ : ℕ) (Λ : WeightedWordData p w₁) (F : Type) [Group F]
    (Φ : WordSymbolFiltration Λ r F) (δ : WordDerivationPair Λ r) (G : Type) [Group G] (α : G →* MulAut F)
    (s : PencilAction Φ δ v j G α), CConst δ i i₁ → v = w₁ + j → i + 1 ≤ r → r + j + 1 ≤ w₁ →
    ∀ M g, w₁ + v + r ≤ M → (∀ f, dev α g f ∈ Φ.S M) →
    (∀ k, (p : ℤ) ^ r ∣ s.u g k) ∧
    (∀ e k, (p : ℤ) ^ r ∣ ∑ k', s.a g k' * δ.A k' e (Λ.x k)) ∧ (p : ℤ) ∣ s.a g 0

def ContactTestNormalForm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (w₁ r v j i i₁ wmax : ℕ) (Λ : WeightedWordData p w₁), RankThreeNumericalBounds p w₁ r v j i i₁ →
    (∀ e, Λ.wt e ≤ wmax) → ∀ (F : Type) [Group F] (Φ : WordSymbolFiltration Λ r F) (δ : WordDerivationPair Λ r),
    CConst δ i i₁ → ∀ (G : Type) [Group G] (α : G →* MulAut F) (s : PencilAction Φ δ v j G α)
    (N : ℕ), v + r + wmax ≤ N → ∀ (g : G) (f : F), s.Test g → dev α g f ∈ Φ.S N →
    ∃ (μ : ℤ) (f' : F), f' ∈ Φ.S (N - v) ∧ (p : ℤ) ^ (N - v - w₁ - i) ∣ μ ∧
      Φ.sg N (dev α g f) - δ.D v j (s.u g) (s.a g) (Φ.sg (N - v) f' + μ • vec Λ.x (s.u g)) ∈
        Fil p Λ.wt (N + (r - i))

def DigitLengthWeightRaising : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (w₁ r v j i i₁ wmax : ℕ) (Λ : WeightedWordData p w₁), RankThreeNumericalBounds p w₁ r v j i i₁ →
    (∀ e, Λ.wt e ≤ wmax) → ∀ (F : Type) [Group F] (Φ : WordSymbolFiltration Λ r F) (δ : WordDerivationPair Λ r),
    CConst δ i i₁ → ∀ (G : Type) [Group G] (α : G →* MulAut F) (s : PencilAction Φ δ v j G α)
    (c : G → F), IsCocycle α c → ∀ N k d, v + r + wmax ≤ N → k < r - i → 2 ≤ d →
    IsCocycleNormalForm Φ s i N k c → (∀ g, HighIn p Λ.wt (d + 1) (N + k + 1) (Φ.sg N (c g))) →
    ∃ f, IsCocycleNormalForm Φ s i N k (tw α c f) ∧ ∀ g, HighIn p Λ.wt d (N + k + 1) (Φ.sg N (tw α c f g))

def DegreeOneTestSymbol : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (w₁ r v j i i₁ wmax : ℕ) (Λ : WeightedWordData p w₁), RankThreeNumericalBounds p w₁ r v j i i₁ →
    (∀ e, Λ.wt e ≤ wmax) → ∀ (F : Type) [Group F] (Φ : WordSymbolFiltration Λ r F) (δ : WordDerivationPair Λ r),
    CConst δ i i₁ → ∀ (G : Type) [Group G] (α : G →* MulAut F) (s : PencilAction Φ δ v j G α)
    (c : G → F), IsCocycle α c → ∀ N, v + r + wmax ≤ N → IsCocycleNormalForm Φ s i N (r - i) c →
    ∀ g, s.Test g → ∃ μ : ℤ, (p : ℤ) ^ (N - v - w₁ - i) ∣ μ ∧
      Φ.sg N (c g) - δ.D v j (s.u g) (s.a g) (μ • vec Λ.x (s.u g)) ∈ Fil p Λ.wt (N + (r - i))

def WedgeMinorAnnihilates : Prop :=
  ∀ (q : ℤ) {E : Type} (t a b : E → ℤ),
    (∀ e e', q ∣ t e * a e' - t e' * a e) → (∀ e e', q ∣ t e * b e' - t e' * b e) →
    ∀ e e' e₀, q ∣ (a e * b e' - a e' * b e) * t e₀

def WordLengthWeightBound : Prop :=
  ∀ (p : ℕ) (w₁ : ℕ) (Λ : WeightedWordData p w₁) (n d : ℕ), n ≤ d * w₁ → ∀ y : WordCombination₃ Λ.E, prj d y ∈ Fil p Λ.wt n

end B
end PadicSections
