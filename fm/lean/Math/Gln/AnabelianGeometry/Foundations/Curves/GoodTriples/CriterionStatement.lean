import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.OddCharacteristicHypothesis

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

section
variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']

def NoGoodPairCondition (p l n : ℕ) (mp : WGa k F n →+ Pic k' F') (Ga Gb A B : HDiv k F) (X₁ : WGa k F n)
    (Ph : Finset (HPlace k F)) : Prop :=
  ∀ (Za Zb DZ : HDiv k F) (hZ : (Ga + Za - Gb - Zb, DZ) ∈ WGa k F n), IsReducedPair Za Zb → Zb ≠ 0 →
    (∀ V, (Za V ≠ 0 ∨ Zb V ≠ 0 ∨ DZ V ≠ 0) → A V = 0 ∧ B V = 0 ∧ V ∉ Ph) →
    mp ⟨_, hZ⟩ = mp X₁ → ¬ NoExactFormTriple p l n (A + Za) (B + Zb) DZ

end

def FieldPairHypotheses (concl : ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F]
      [Field k'] [Field F'] [Algebra k' F'] (mp : WGa k F n →+ Pic k' F') (Ga Gb A B : HDiv k F)
      (X₁ : WGa k F n) (h : (A - Ga - (B - Gb), (0 : HDiv k F)) ∈ WGa k F n)
      (Ph : Finset (HPlace k F)), Prop) : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field k'] [IsAlgClosed k'] [CharP k' p] [Field F'] [Algebra k' F'],
    p.Prime → p ≠ 2 → l.Prime → (l : k) ≠ 0 → (∃ a : ℕ, n = l ^ a) → p < n →
    IsFunField k F → IsFunField k' F' →
    ∀ (β : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F'), TIn p l n β mp →
    ∀ (Ga Gb A B : HDiv k F) (X₁ : WGa k F n) (a b : F), a ≠ 0 → b ≠ 0 →
      IsDivOf k F a (A - Ga) → IsDivOf k F b (B - Gb) →
      0 ≤ A → 0 ≤ B → (∀ V, A V ≤ 1) → (∀ V, B V ≤ 1) →
      ∀ (h : (A - Ga - (B - Gb), (0 : HDiv k F)) ∈ WGa k F n) (Ph : Finset (HPlace k F)),
        concl p l n k F k' F' mp Ga Gb A B X₁ h Ph

def CriterionNecessary : Prop :=
  FieldPairHypotheses fun p l n _ _ _ _ _ _ _ _ _ _ mp Ga Gb A B X₁ h Ph =>
    ClassHasNoGoodReducedPair p l n (mp (X₁ + ⟨_, h⟩)) → NoGoodPairCondition p l n mp Ga Gb A B X₁ Ph

def CriterionSufficient : Prop :=
  FieldPairHypotheses fun p l n _ _ _ _ _ _ _ _ _ _ mp Ga Gb A B X₁ h Ph =>
    NoGoodPairCondition p l n mp Ga Gb A B X₁ Ph → ClassHasNoGoodReducedPair p l n (mp (X₁ + ⟨_, h⟩))

def NoGoodPairCriterion : Prop :=
  FieldPairHypotheses fun p l n _ _ _ _ _ _ _ _ _ _ mp Ga Gb A B X₁ h Ph =>
    (ClassHasNoGoodReducedPair p l n (mp (X₁ + ⟨_, h⟩)) ↔ NoGoodPairCondition p l n mp Ga Gb A B X₁ Ph)

theorem no_good_pair_criterion_of_both_directions (h₁ : CriterionNecessary) (h₂ : CriterionSufficient) : NoGoodPairCriterion := by
  intro p l n k F k' F' _ _ _ _ _ _ _ _ _ _ hp hp2 hl hl0 hn hpn hF hF' β mp hT Ga Gb A B X₁ a b
    ha hb hA hB hA0 hB0 hA1 hB1 h Ph
  exact ⟨h₁ p l n k F k' F' hp hp2 hl hl0 hn hpn hF hF' β mp hT Ga Gb A B X₁ a b ha hb hA hB hA0 hB0
      hA1 hB1 h Ph,
    h₂ p l n k F k' F' hp hp2 hl hl0 hn hpn hF hF' β mp hT Ga Gb A B X₁ a b ha hb hA hB hA0 hB0
      hA1 hB1 h Ph⟩

end G
end PadicSections

end
