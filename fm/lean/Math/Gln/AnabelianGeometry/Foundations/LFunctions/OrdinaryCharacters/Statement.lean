import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PrimeToPHomForm.OrdinaryWords

noncomputable section

namespace PadicSections
namespace G

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

def ManyKummerWordsOrdinary : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (y th : HE.Cl K) (F : Subfield (HE.Cl K)),
    F = Subfield.closure ((kF (K := K) p : Set (HE.Cl K)) ∪ {y, th}) → PrimeToPHomForm.GenGe2 (p := p) F →
    (PrimeToPHomForm.ConstantsAdjoinElement (K := K) (p := p) y).relfinrank F ≠ 0 → ¬ p ∣ (PrimeToPHomForm.ConstantsAdjoinElement (K := K) (p := p) y).relfinrank F →
    ∀ (l m : ℕ), l.Prime → l ≠ p → 1 ≤ m → m < l →
    ∀ X : Fin m → Set (HE.Cl K),
      (∀ i, X i ⊆ PrimeToPHomForm.Adm (p := p) F) → (∀ i, ∀ a ∈ X i, a ≠ 0) →
      (∀ i, ∀ a ∈ X i, ∀ b ∈ X i, a * b ∈ X i) → (∀ i, ∀ a ∈ X i, a⁻¹ ∈ X i) →
      (∀ i, ∀ f ∈ F, f ≠ 0 → f ∈ X i) →
      (∀ i, ¬ ∀ w ∈ PrimeToPHomForm.Adm (p := p) F, w ≠ 0 → w ^ l ∈ F → w ∈ X i) →
      ∃ w : HE.Cl K, w ≠ 0 ∧ (∀ i, w ∉ X i) ∧ PrimeToPHomForm.IsOrdinaryKummerGenerator (p := p) F y w

end G
end PadicSections
