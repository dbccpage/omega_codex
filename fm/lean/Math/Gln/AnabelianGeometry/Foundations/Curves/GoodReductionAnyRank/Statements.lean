import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Statement

noncomputable section

namespace PadicSections
namespace G

open B

def ResidueValuationSubringOfLe {k₁ : Type} [Field k₁] (O O₁ : ValuationSubring k₁) (_h : O ≤ O₁) :
    ValuationSubring (IsLocalRing.ResidueField O₁) where
  carrier := {x | ∃ a : O₁, (a : k₁) ∈ O ∧ IsLocalRing.residue O₁ a = x}
  zero_mem' := ⟨0, O.zero_mem, map_zero _⟩
  one_mem' := ⟨1, O.one_mem, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, O.add_mem _ _ ha hb, map_add _ _ _⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, O.mul_mem _ _ ha hb, map_mul _ _ _⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, O.neg_mem _ ha, map_neg _ _⟩
  mem_or_inv_mem' := by
    intro x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    by_cases hx : IsLocalRing.residue O₁ a = 0
    · left; exact ⟨0, O.zero_mem, by rw [hx, map_zero]⟩
    have hu : IsUnit a := by
      by_contra hna
      exact hx ((IsLocalRing.residue_eq_zero_iff a).2 ((IsLocalRing.mem_maximalIdeal a).2 hna))
    obtain ⟨u, rfl⟩ := hu
    rcases O.mem_or_inv_mem (u : O₁) with h1 | h1
    · left; exact ⟨u, h1, rfl⟩
    · right
      refine ⟨(u⁻¹ : O₁ˣ), ?_, ?_⟩
      · have : ((u⁻¹ : O₁ˣ) : O₁) = ((u : O₁) : k₁)⁻¹ :=
          eq_inv_of_mul_eq_one_left (by exact_mod_cast congrArg Subtype.val u.inv_mul)
        rw [this]; exact h1
      · exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])

def ResidueFieldClosedSmallerTrdeg : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k₁ : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p]
    (O₁ : ValuationSubring k₁), O₁ ≠ ⊤ → ∀ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁ →
    IsAlgClosed (IsLocalRing.ResidueField O₁) ∧ CharP (IsLocalRing.ResidueField O₁) p ∧
      ∃ s' : Finset (IsLocalRing.ResidueField O₁), s'.card < s.card ∧
        Algebra.IsAlgebraic (Subfield.closure (s' : Set (IsLocalRing.ResidueField O₁)))
          (IsLocalRing.ResidueField O₁)

def ExistsRankOneCoarsening : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k₁ : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p],
    (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
    ∀ O : ValuationSubring k₁, O ≠ ⊤ → ∃ O₁ : ValuationSubring k₁, O ≤ O₁ ∧ GrdRankOne O₁ ∧
      ∀ τ : k₁ ≃+* k₁, (∀ c, c ∈ O ↔ τ c ∈ O) → ∀ c, c ∈ O₁ ↔ τ c ∈ O₁

def InertiaConditionCoarsening : Prop :=
  ∀ (l n : ℕ) (k₁ L A : Type) [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A]
    (S : Fin n → HPlace k₁ L) (O O₁ : ValuationSubring k₁), O ≤ O₁ →
    HR.InO k₁ L A l S O → HR.InO k₁ L A l S O₁

def GoodReductionTrivialValuation : Prop :=
  ∀ (l n g : ℕ) (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A] (S : Fin n → HPlace k₁ L), HR.IsHyperbolicCurveData k₁ L A g S → TowerHasGoodReductionAt l n g k₁ L A S ⊤

def GoodReductionComposition : Prop :=
  ∀ (l n g : ℕ) (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A] (S : Fin n → HPlace k₁ L), HR.IsHyperbolicCurveData k₁ L A g S →
  ∀ (O O₁ : ValuationSubring k₁) (h : O ≤ O₁),
    (∀ τ : k₁ ≃+* k₁, (∀ c, c ∈ O ↔ τ c ∈ O) → ∀ c, c ∈ O₁ ↔ τ c ∈ O₁) →
    HR.InO k₁ L A l S O → TowerHasGoodReductionAt l n g k₁ L A S O₁ →
    (∀ (Lb Ab : Type) [Field Lb] [Field Ab] [Algebra (IsLocalRing.ResidueField O₁) Lb] [Algebra Lb Ab]
      (Sb : Fin n → HPlace (IsLocalRing.ResidueField O₁) Lb),
      HR.IsHyperbolicCurveData (IsLocalRing.ResidueField O₁) Lb Ab g Sb →
      HR.InO (IsLocalRing.ResidueField O₁) Lb Ab l Sb (ResidueValuationSubringOfLe O O₁ h) →
      TowerHasGoodReductionAt l n g (IsLocalRing.ResidueField O₁) Lb Ab Sb (ResidueValuationSubringOfLe O O₁ h)) →
    TowerHasGoodReductionAt l n g k₁ L A S O

end G
end PadicSections
