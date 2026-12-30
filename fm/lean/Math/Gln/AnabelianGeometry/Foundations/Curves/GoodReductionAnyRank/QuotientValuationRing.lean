import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.Statements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.CompositeValuation

noncomputable section

namespace PadicSections
namespace G

section
variable {k₁ : Type} [Field k₁] {O O₁ : ValuationSubring k₁} (h : O ≤ O₁)

theorem residue_eq_zero_iff_valuation_lt_one₂ (a : O₁) :
    IsLocalRing.residue O₁ a = 0 ↔ O₁.valuation (a : k₁) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

include h in
theorem valuation_lt_one_of_overring_valuation_lt_one (x : k₁) (hx : O₁.valuation x < 1) : O.valuation x < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₉] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (fun h' => hx (h h'))

include h in
theorem mem_of_overring_valuation_lt_one (x : k₁) (hx : O₁.valuation x < 1) : x ∈ O :=
  O.mem_of_valuation_le_one _ (le_of_lt (valuation_lt_one_of_overring_valuation_lt_one h x hx))

theorem residue_mem_residueValuationSubringOfLe_iff (a : O₁) :
    IsLocalRing.residue O₁ a ∈ ResidueValuationSubringOfLe O O₁ h ↔ (a : k₁) ∈ O := by
  constructor
  · rintro ⟨b, hb, hba⟩
    have h0 : IsLocalRing.residue O₁ (a - b) = 0 := by rw [map_sub, hba, sub_self]
    rw [residue_eq_zero_iff_valuation_lt_one₂] at h0
    have h1 := mem_of_overring_valuation_lt_one h _ h0
    have : (a : k₁) = ((a - b : O₁) : k₁) + (b : k₁) := by push_cast; ring
    rw [this]; exact O.add_mem _ _ h1 hb
  · intro ha; exact ⟨a, ha, rfl⟩

def ToResidueValuationSubring : O →+* ResidueValuationSubringOfLe O O₁ h :=
  ((IsLocalRing.residue O₁).comp (ValuationSubring.inclusion O O₁ h)).codRestrict
    (ResidueValuationSubringOfLe O O₁ h) (fun c => ⟨_, c.2, rfl⟩)

theorem toResidueValuationSubring_coe (c : O) :
    ((ToResidueValuationSubring h c : ResidueValuationSubringOfLe O O₁ h) : IsLocalRing.ResidueField O₁) =
      IsLocalRing.residue O₁ ⟨c, h c.2⟩ := rfl

theorem toResidueValuationSubring_surj : Function.Surjective (ToResidueValuationSubring h) := by
  rintro ⟨d, a, ha, rfl⟩
  exact ⟨⟨a, ha⟩, Subtype.ext rfl⟩

end

end G
end PadicSections

namespace PadicSections
namespace G

section
variable {k₁ : Type} [Field k₁] {O O₁ : ValuationSubring k₁} (h : O ≤ O₁)

theorem toResidueValuationSubring_max (c : O) :
    ToResidueValuationSubring h c ∈ IsLocalRing.maximalIdeal (ResidueValuationSubringOfLe O O₁ h) ↔
      c ∈ IsLocalRing.maximalIdeal O := by
  rw [ValuationSubring.valuation_lt_one_iff, ValuationSubring.valuation_lt_one_iff,
    valuation_lt_one_iff_eq_zero_or_inv_not_mem₉, valuation_lt_one_iff_eq_zero_or_inv_not_mem₉, toResidueValuationSubring_coe]
  by_cases hv : O₁.valuation (c : k₁) < 1
  · have hr : IsLocalRing.residue O₁ ⟨c, h c.2⟩ = 0 := (residue_eq_zero_iff_valuation_lt_one₂ _).2 hv
    simp only [hr, true_or, true_iff]
    have := valuation_lt_one_of_overring_valuation_lt_one h _ hv
    rwa [valuation_lt_one_iff_eq_zero_or_inv_not_mem₉] at this
  · have hr : IsLocalRing.residue O₁ ⟨c, h c.2⟩ ≠ 0 := fun h0 => hv ((residue_eq_zero_iff_valuation_lt_one₂ _).1 h0)
    rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₉, not_or, not_not] at hv
    obtain ⟨hc0, hci⟩ := hv
    have hprod := residueHom_mul_residueHom_inv O₁ (IsLocalRing.residue O₁) _ hc0 (h c.2) hci
    rw [← eq_inv_of_mul_eq_one_right hprod, residue_mem_residueValuationSubringOfLe_iff]
    simp [hr, hc0]

def ToResidueValuationSubringResidue : O →+* IsLocalRing.ResidueField (ResidueValuationSubringOfLe O O₁ h) :=
  (IsLocalRing.residue _).comp (ToResidueValuationSubring h)

theorem toResidueValuationSubringResidue_surj : Function.Surjective (ToResidueValuationSubringResidue h) :=
  IsLocalRing.residue_surjective.comp (toResidueValuationSubring_surj h)

theorem toResidueValuationSubringResidue_ker : RingHom.ker (ToResidueValuationSubringResidue h) = IsLocalRing.maximalIdeal O := by
  ext c
  rw [RingHom.mem_ker]
  show IsLocalRing.residue _ (ToResidueValuationSubring h c) = 0 ↔ _
  rw [IsLocalRing.residue_eq_zero_iff, toResidueValuationSubring_max]

def ResidueValuationSubringResidueEquiv : IsLocalRing.ResidueField O ≃+* IsLocalRing.ResidueField (ResidueValuationSubringOfLe O O₁ h) :=
  (Ideal.quotEquivOfEq (toResidueValuationSubringResidue_ker h).symm).trans
    (RingHom.quotientKerEquivOfSurjective (toResidueValuationSubringResidue_surj h))

theorem residueValuationSubringResidueEquiv_res (c : O) :
    ResidueValuationSubringResidueEquiv h (IsLocalRing.residue O c) =
      IsLocalRing.residue _ (ToResidueValuationSubring h c) := rfl

end

end G
end PadicSections
