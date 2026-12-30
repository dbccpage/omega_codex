import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Statement
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement

namespace PadicSections
namespace G
namespace Kal
open B MultiplicityOne₂ FrattiniFrame

def R3 (l : ℕ) [Fact l.Prime] {U : Type} [Group U] [TopologicalSpace U] (Z : Set U) : Prop :=
  ∃ χ : Fin 3 → U → ℤ_[l], (∀ i, Continuous (χ i) ∧ (∀ a b, χ i (a * b) = χ i a + χ i b) ∧ ∀ z ∈ Z, χ i z = 0) ∧ LinearIndependent ℤ_[l] χ
def ThreeCharactersIffHyperbolic : Prop := ∀ (l : ℕ) [Fact l.Prime] (C : Cv l), R3 l (∅ : Set (towerGaloisGroup₂ C.k C.L C.A l ∅)) ↔ twHypS (∅ : Set (HPlace C.k C.L))
def FilledLayerGenusFrobenius : Prop := ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)), twHypS S → ∀ H : Subgroup (towerGaloisGroup₂ C.k C.L C.A l S), IsOpen (H : Set (towerGaloisGroup₂ C.k C.L C.A l S)) →
  ∃ (C₁ : Cv l) (j : C.L →+* C₁.L) (ι : twT C₁.k C₁.L C₁.A l ∅ →+* twT C.k C.L C.A l S) (r : H →* towerGaloisGroup₂ C₁.k C₁.L C₁.A l ∅),
    Continuous r ∧ Function.Surjective r ∧ (∀ s y, ι (r s y) = (s : towerGaloisGroup₂ C.k C.L C.A l S) (ι y)) ∧ (∀ x, ι (algebraMap _ _ (j x)) = algebraMap _ _ x) ∧
    (∀ s, r s = 1 ↔ (s : towerGaloisGroup₂ C.k C.L C.A l S) ∈ (Subgroup.closure {x | x ∈ H ∧ ∃ y ∈ S, ∃ W, CurveTraceFormula.lies W y ∧ x ∈ twStab W}).topologicalClosure) ∧
    (∀ W : towerPlace C.k C.L C.A l S, ∃ W₁ : towerPlace C₁.k C₁.L C₁.A l ∅, W₁.1 = W.1.comap ι) ∧
    (ptBig H → twHypS (∅ : Set (HPlace C₁.k C₁.L))) ∧
    ∀ Q ph, twFrob Q ph → (∀ s s', twIsConj ph s s' → (s ∈ H ↔ s' ∈ H)) → ∃ ph₁, twFrob Q ph₁ ∧ ∀ y, ι (ph₁ y) = ph (ι y)
def FrobeniusActionClosureOfFilledLayer : Prop := ThreeCharactersIffHyperbolic → FilledLayerGenusFrobenius → FrobeniusActionClosureProperties

end Kal
end G
end PadicSections
