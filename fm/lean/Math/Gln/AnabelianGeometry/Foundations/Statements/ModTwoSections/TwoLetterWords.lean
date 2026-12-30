import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ModTwoSections.Part01
import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation

noncomputable section

namespace PadicSections
namespace G
namespace ModTwoSections

abbrev TwoLetterWord : Type := List Bool

abbrev A : Type := TwoLetterWord → Z2

def ad (u : Bool → Z2) (c : A) : A
  | [] => 0
  | b :: w => u b * c w + c (b :: w).dropLast * u ((b :: w).getLast (by simp))

def SymmetricEvenWordVanishing (k : ℕ) (c : A) : Prop := (∀ w w' : TwoLetterWord, w.length = k → w.Perm w' → c w = c w') →
  ∀ w : TwoLetterWord, w.length = k → Even (w.count false) → c w = 0

def W1 : Prop := ∀ (u : Bool → Z2) (c : A) (k : ℕ), u ≠ 0 → (∀ b, c (List.replicate k b) = 0) →
  (∀ w, w.length = k + 1 → ad u c w = 0) → ∀ w, w.length = k → c w = 0

def W2 : Prop := ∀ (a b c : A) (k : ℕ), SymmetricEvenWordVanishing k a → SymmetricEvenWordVanishing k b →
  (∀ w, w.length = k + 1 → ad (Pi.single true 1) a w = ad (Pi.single false 1) b w ∧
    ad (Pi.single true 1) a w = ad 1 c w) → ∀ w, w.length = k → a w = 0

def l1 (c : A) : Bool → Z2 := fun b => c [b]

section
variable {F : Type} [Group F] [TopologicalSpace F]

def IsInnerModThirdFiltration (S : ℕ → Subgroup F) (x : Bool → F) (σ : ℕ → F → A) (ψ : MulAut F) (u : Bool → Z2) : Prop :=
  ∃ t, l1 (σ 1 t) = u ∧ ∀ b, (t * x b * t⁻¹)⁻¹ * ψ (x b) ∈ S 3

def FiltrationOpenNormal (x : Bool → F) (S : ℕ → Subgroup F) (σ : ℕ → F → A) : Prop :=
  S 1 = ⊤ ∧ Antitone S ∧ (⨅ m, S m) = ⊥ ∧ (∀ m, IsOpen (S m : Set F) ∧ (S m).Normal) ∧
    ∀ b, l1 (σ 1 (x b)) = Pi.single b 1

def FiltrationSymbolAdditive (_x : Bool → F) (S : ℕ → Subgroup F) (σ : ℕ → F → A) : Prop :=
  ∀ m, 1 ≤ m → ∀ f ∈ S m, (σ m f = 0 ↔ f ∈ S (m + 1)) ∧ (∀ w, w = [] ∨ m < w.length → σ m f w = 0) ∧
    ∀ g ∈ S m, σ m (f * g) = σ m f + σ m g

def FiltrationSquareLaw (_x : Bool → F) (S : ℕ → Subgroup F) (σ : ℕ → F → A) : Prop :=
  ∀ m, 1 ≤ m → ∀ f ∈ S m, f ^ 2 ∈ S (m + 1) ∧ (2 ≤ m → σ (m + 1) (f ^ 2) = σ m f) ∧
    ∀ b b', σ 2 (f ^ 2) [b] = σ 1 f [b] ∧ σ 2 (f ^ 2) [b, b'] = σ 1 f [b] * σ 1 f [b']

def FiltrationAutAction (x : Bool → F) (S : ℕ → Subgroup F) (σ : ℕ → F → A) : Prop :=
  ∀ (ψ : MulAut F) u, Continuous ψ → IsInnerModThirdFiltration S x σ ψ u → ∀ m, 1 ≤ m → ∀ f ∈ S m,
    f⁻¹ * ψ f ∈ S (m + 1) ∧ σ (m + 1) (f⁻¹ * ψ f) = ad u (σ m f)

def FiltrationLieSymbol (_x : Bool → F) (S : ℕ → Subgroup F) (σ : ℕ → F → A) : Prop :=
  ∀ m, 2 ≤ m → ∀ f ∈ S m, (∀ b, σ m f [b, b] = σ m f [b]) ∧
    ∀ k, 3 ≤ k → SymmetricEvenWordVanishing k (σ m f) ∧ ∀ b, σ m f (List.replicate k b) = 0

structure IsSymbolFiltration (x : Bool → F) (S : ℕ → Subgroup F) (σ : ℕ → F → A) : Prop where
  top : FiltrationOpenNormal x S σ
  add : FiltrationSymbolAdditive x S σ
  sq : FiltrationSquareLaw x S σ
  act : FiltrationAutAction x S σ
  lie : FiltrationLieSymbol x S σ

end

def TwoGeneratorFiltrationProposition : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (x : Bool → F)
  (S : ℕ → Subgroup F) (σ : ℕ → F → A), IsSymbolFiltration x S σ →
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (I : Set G) (J : Type) (n φ : J → G)
    (α : G →* MulAut F) (u : G → Bool → Z2) (ε : G → F) (f : J → F), ModTwoCharacterCriterion I n φ → (∀ b, IsSmoothCharacterTrivialOn I (u · b)) →
    IsIndependentCharacterPair u → (∀ g, Continuous (α g) ∧ IsInnerModThirdFiltration S x σ (α g) (u g)) → Continuous ε →
    (∀ g h, ε (g * h) = ε g * α g (ε h)) → (∀ i ∈ I, ε i = 1) →
    (∀ j, u (n j) = l1 (σ 1 (f j)) ∧ ε (n j) = f j ^ 2 ∧ ε (φ j) = (f j)⁻¹ * α (φ j) (f j)) → ∀ g, ε g = 1

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

def IsMagnusExpansion (x : Bool → F) (μ : F → TwoLetterWord → ℤ_[2]) : Prop := (∀ w, Continuous (μ · w)) ∧ (∀ f, μ f [] = 1) ∧
  (∀ f g w, μ (f * g) w = ∑ i ∈ Finset.range (w.length + 1), μ f (w.take i) * μ g (w.drop i)) ∧
  (∀ b w, μ (x b) w = if w = [] ∨ w = [b] then 1 else 0) ∧ (∀ f, (∀ w, w ≠ [] → μ f w = 0) → f = 1) ∧
  (Subgroup.closure (Set.range x)).topologicalClosure = ⊤

end

def inf : TwoLetterWord → TwoLetterWord → Multiset TwoLetterWord
  | [], v => {v}
  | u, [] => {u}
  | a :: u, b :: v => (inf u (b :: v)).map (a :: ·) + (inf (a :: u) v).map (b :: ·) +
      if a = b then (inf u v).map (a :: ·) else 0

def IsWordCoeffFiltration {F : Type} [Group F] (μ : F → TwoLetterWord → ℤ_[2]) (S : ℕ → Subgroup F) (σ : ℕ → F → A) : Prop :=
  ∀ m f, (f ∈ S m ↔ ∀ w, w ≠ [] → 2 ^ (m - w.length) ∣ μ f w) ∧ ∀ w, (w = [] ∨ m < w.length → σ m f w = 0) ∧
    ∀ c : ℤ_[2], w ≠ [] → w.length ≤ m → μ f w = 2 ^ (m - w.length) * c → σ m f w = PadicInt.toZMod c

def M0 : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (x : Bool → F),
  IsPresented 2 F x ∅ → ∃ μ, IsMagnusExpansion x μ

def ForMagnusExpansions (X : ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F], (Bool → F) →
    (F → TwoLetterWord → ℤ_[2]) → Prop) : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (x : Bool → F) (μ : F → TwoLetterWord → ℤ_[2]),
    IsMagnusExpansion x μ → X F x μ

def M1 : Prop := ForMagnusExpansions fun _F _ _ _ _x μ => ∀ f u v, μ f u * μ f v = ((inf u v).map (μ f)).sum

def M2 : Prop := ForMagnusExpansions fun _F _ _ _ _x μ => ∃ S σ, IsWordCoeffFiltration μ S σ

def M3 : Prop := ForMagnusExpansions fun _F _ _ _ x μ => ∀ S σ, IsWordCoeffFiltration μ S σ → FiltrationOpenNormal x S σ ∧ FiltrationSymbolAdditive x S σ ∧ FiltrationSquareLaw x S σ

def M4 : Prop := ForMagnusExpansions fun _F _ _ _ x μ => ∀ S σ, IsWordCoeffFiltration μ S σ → FiltrationAutAction x S σ

def M5 : Prop := ForMagnusExpansions fun _F _ _ _ x μ => ∀ S σ, IsWordCoeffFiltration μ S σ → FiltrationLieSymbol x S σ

def F0 : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] (x : Bool → F),
  IsPresented 2 F x ∅ → ∃ S σ, IsSymbolFiltration x S σ

def MagnusFirstImplication : Prop := M3 → M4

def TwoLetterWordReduction : Prop := M1 → M5

def MagnusSecondImplication : Prop := M0 → M2 → M3 → M4 → M5 → F0

def CoOf : Prop := W1 → W2 → TwoGeneratorFiltrationProposition

end ModTwoSections
end G
end PadicSections
