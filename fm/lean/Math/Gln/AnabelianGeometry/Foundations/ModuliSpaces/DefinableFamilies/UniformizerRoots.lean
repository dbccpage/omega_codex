import Mathlib
import Gln.AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.RamifiedCharacter

noncomputable section

namespace PadicSections
namespace G
namespace FixedPointSeriesCongruence
open HR Function Classical LabelledCurveModuli B FrattiniFrame

def L4 : Prop := ∀ Φ : Fa, Φ.IsValidFamily → ∀ i (D : Set _), Set.range (Φ.X i).S ⊆ D → ∀ V ∈ D, ∃ t, IsUnif V t ∧
  ∀ y : (Φ.X i).A, y ^ Φ.l ^ Φ.b = algebraMap _ _ t → y ∈ twT Φ.k (Φ.X i).L (Φ.X i).A Φ.l D
def L5 : Prop := ∀ Φ : Fa, Φ.IsValidFamily → ∀ i (D : Set _) (y : (Φ.X i).A), y ∈ twT Φ.k (Φ.X i).L (Φ.X i).A Φ.l D ↔
  y ∈ separableClosure (Φ.X i).L (Φ.X i).A ∧ ∀ σ : (Φ.X i).G, (∀ t ∈ twT Φ.k (Φ.X i).L (Φ.X i).A Φ.l D, σ t = t) → σ y = y

def K0 : Prop := ∀ Φ : Fa, Φ.IsValidFamily → ∀ i (D : Set (HPlace Φ.k (Φ.X i).L)), D.Finite → Set.range (Φ.X i).S ⊆ D →
  ∃ rs : (Φ.X i).G →* towerGaloisGroup₂ Φ.k (Φ.X i).L (Φ.X i).A Φ.l D, Continuous rs ∧ Function.Surjective rs ∧
    (∀ σ t, ((rs σ t : twT Φ.k (Φ.X i).L (Φ.X i).A Φ.l D) : (Φ.X i).A) = σ (t : (Φ.X i).A)) ∧
    (∀ j, (frattiniSeries₂ _ Φ.l j).comap rs = LevelQuotientKernel (Φ.X i) Φ.l D j) ∧
    (∀ V ∈ D, rs '' (Φ.X i).Can (Φ.l ^ Φ.b) (Φ.ζ i) V = {si | ∃ W : towerPlace Φ.k (Φ.X i).L (Φ.X i).A Φ.l D,
      W.1.comap (algebraMap (Φ.X i).L _) = V.1 ∧ IsCanonicalGeneratorAtLevel Φ.l Φ.b (Φ.ζ i) W si}) ∧
    ∀ H : Subgroup (towerGaloisGroup₂ Φ.k (Φ.X i).L (Φ.X i).A Φ.l D), IsOpen (H : Set (towerGaloisGroup₂ Φ.k (Φ.X i).L (Φ.X i).A Φ.l D)) → ∀ a : (Φ.X i).A,
      a ∈ SeparableFixedField₂ (Φ.X i) (H.comap rs) ↔ ∃ t ∈ IntermediateField.fixedField H, (t : (Φ.X i).A) = a
def UniformizerRootsBaseImplication : Prop := E0 → K0
def UniformizerRootsFirstImplication : Prop := H0a → H0b → K0 → K3

def UniformizerRootsSecondImplication : Prop := E0 → L4 → L5 → K0

def ForAllLabelledCurvesDistinctPrimes (P : ∀ (p l n : ℕ) (k : Type) [Field k] (_ : Cu k n), Prop) : Prop := ∀ p l n : ℕ, p.Prime → l.Prime → p ≠ l →
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (X : Cu k n), IsFunField k X.L → IsAlgClosed X.A → Algebra.IsAlgebraic X.L X.A → P p l n k X
def H0g : Prop := ForAllLabelledCurvesDistinctPrimes fun _ l _ k _ X => ∀ (b : ℕ) (ζ : k), IsPrimitiveRoot ζ (l ^ b) → ∀ V : HPlace k X.L,
  (∃ W : ValuationSubring X.A, W.comap (algebraMap _ _) = V.1) ∧ ∀ W : ValuationSubring X.A, W.comap (algebraMap _ _) = V.1 →
  (∀ W' : ValuationSubring X.A, W'.comap (algebraMap _ _) = V.1 → ∃ σ : X.G, ∀ t, σ t ∈ W' ↔ t ∈ W) ∧
  (∃ σ ∈ X.Can (l ^ b) ζ V, ∀ t, σ t ∈ W ↔ t ∈ W) ∧ (∀ σ : X.G, (∀ t, σ t ∈ W ↔ t ∈ W) → ∀ t ∈ W, W.valuation (σ t - t) < 1) ∧
  ∀ σ ∈ X.Can (l ^ b) ζ V, (∀ t, σ t ∈ W ↔ t ∈ W) → ∀ (Γ : Type) [Group Γ] [Finite Γ], IsPGroup l Γ →
    ∀ μ : X.G →* Γ, IsOpen (μ.ker : Set X.G) → (1 ≤ b → μ '' {σ' | ∀ t, σ' t ∈ W ↔ t ∈ W} = Subgroup.zpowers (μ σ)) ∧
      (1 ≤ b → μ '' {σ' | σ' ∈ X.Can (l ^ b) ζ V ∧ ∀ t, σ' t ∈ W ↔ t ∈ W} = {γ | ∃ e : ℕ, γ = μ σ ^ (1 + l ^ b * e)})

end FixedPointSeriesCongruence
end G
end PadicSections
