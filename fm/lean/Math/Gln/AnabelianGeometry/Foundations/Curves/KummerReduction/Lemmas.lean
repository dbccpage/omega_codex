import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerReduction.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem not_exists_pow_eq_of_residue_not_pow {F Fb : Type} [Field F] [Field Fb] (A : ValuationSubring F)
    (res : A →+* Fb) (l : ℕ) (hl : l ≠ 0) (f : F) (hf : f ∈ A)
    (h : ¬ ∃ c : Fb, c ^ l = res ⟨f, hf⟩) : ¬ ∃ c : F, c ^ l = f := by
  rintro ⟨c, rfl⟩
  have hc : c ∈ A := by
    by_contra hc
    have h1 : 1 < A.valuation c := by
      rw [← not_le, A.valuation_le_one_iff]; exact hc
    have h2 : A.valuation (c ^ l) ≤ 1 := (A.valuation_le_one_iff _).2 hf
    rw [map_pow] at h2
    exact absurd h2 (not_le.2 (one_lt_pow₀ h1 hl))
  refine h ⟨res ⟨c, hc⟩, ?_⟩
  rw [← map_pow]
  congr 1

theorem isGenus_unique₂ {k F : Type} [Field k] [Field F] [Algebra k F] {g₁ g₂ : ℤ}
    (h₁ : IsGenus k F g₁) (h₂ : IsGenus k F g₂) : g₁ = g₂ := by
  obtain ⟨D₁, hD₁⟩ := h₁.2
  obtain ⟨D₂, hD₂⟩ := h₂.2
  have a := (h₂.1 D₁).2
  have b := (h₁.1 D₂).2
  omega

open Classical in
def NonDivisiblePlaces {K F : Type} [Field K] [Field F] [Algebra K F] (l : ℕ) (D : HDiv K F) :
    Finset (HPlace K F) :=
  D.support.filter fun P => ¬ (l : ℤ) ∣ D P

theorem mem_nonDivisiblePlaces_iff {K F : Type} [Field K] [Field F] [Algebra K F] (l : ℕ) (D : HDiv K F)
    (P : HPlace K F) : P ∈ NonDivisiblePlaces l D ↔ ¬ (l : ℤ) ∣ D P := by
  unfold NonDivisiblePlaces
  rw [Finset.mem_filter, Finsupp.mem_support_iff]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨fun h0 => h (h0 ▸ dvd_zero _), h⟩

def ReductionKeepsNonDivisibleCount : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F))
    (l : ℕ), l.Prime → ∀ (R : GoodReductionWithPlaces E O F Fb S) (D : HDiv E F), AllDegOne E F →
      (∀ P, P ∉ S → (l : ℤ) ∣ D P) →
      (NonDivisiblePlaces l D).card = (NonDivisiblePlaces l (R.Gr.redDiv2 R.h D)).card

end G
end PadicSections
