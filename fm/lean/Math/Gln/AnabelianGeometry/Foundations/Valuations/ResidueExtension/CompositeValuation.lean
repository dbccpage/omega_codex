import Mathlib

noncomputable section

namespace PadicSections
namespace G

variable {K : Type} [Field K] (w : ValuationSubring K)
  (V : ValuationSubring (IsLocalRing.ResidueField w))

def compositeValuationSubring : ValuationSubring K where
  carrier := {a | ∃ h : a ∈ w, IsLocalRing.residue w ⟨a, h⟩ ∈ V}
  zero_mem' := ⟨w.zero_mem, by
    have : (⟨0, w.zero_mem⟩ : w) = 0 := rfl
    rw [this, map_zero]; exact V.zero_mem⟩
  one_mem' := ⟨w.one_mem, by
    have : (⟨1, w.one_mem⟩ : w) = 1 := rfl
    rw [this, map_one]; exact V.one_mem⟩
  add_mem' := by
    rintro a b ⟨ha, hra⟩ ⟨hb, hrb⟩
    refine ⟨w.add_mem _ _ ha hb, ?_⟩
    have : (⟨a + b, w.add_mem _ _ ha hb⟩ : w) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [this, map_add]; exact V.add_mem _ _ hra hrb
  mul_mem' := by
    rintro a b ⟨ha, hra⟩ ⟨hb, hrb⟩
    refine ⟨w.mul_mem _ _ ha hb, ?_⟩
    have : (⟨a * b, w.mul_mem _ _ ha hb⟩ : w) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [this, map_mul]; exact V.mul_mem _ _ hra hrb
  neg_mem' := by
    rintro a ⟨ha, hra⟩
    refine ⟨w.neg_mem _ ha, ?_⟩
    have : (⟨-a, w.neg_mem _ ha⟩ : w) = -⟨a, ha⟩ := rfl
    rw [this, map_neg]; exact V.neg_mem _ hra
  mem_or_inv_mem' := by
    intro a
    by_cases ha : a ∈ w
    · rcases V.mem_or_inv_mem (IsLocalRing.residue w ⟨a, ha⟩) with h | h
      · exact Or.inl ⟨ha, h⟩
      · by_cases h0 : IsLocalRing.residue w ⟨a, ha⟩ = 0
        · exact Or.inl ⟨ha, h0 ▸ V.zero_mem⟩
        · have hu : IsUnit (⟨a, ha⟩ : w) := by
            by_contra hnu
            exact h0 ((IsLocalRing.residue_eq_zero_iff _).2 hnu)
          obtain ⟨u, hu⟩ := hu
          have hinv : a⁻¹ ∈ w := by
            have hua : ((u : w) : K) = a := by rw [hu]
            have e : ((u⁻¹ : wˣ) : w).1 * a = 1 := by
              rw [← hua]; exact_mod_cast congrArg Subtype.val u.inv_mul
            have ha0 : a ≠ 0 := by
              intro h; rw [h, mul_zero] at e; exact zero_ne_one e
            rw [show a⁻¹ = ((u⁻¹ : wˣ) : w).1 from (eq_inv_of_mul_eq_one_left e).symm]
            exact ((u⁻¹ : wˣ) : w).2
          refine Or.inr ⟨hinv, ?_⟩
          have ha0 : a ≠ 0 := by
            intro h
            apply h0
            have : (⟨a, ha⟩ : w) = 0 := Subtype.ext h
            rw [this, map_zero]
          have e : IsLocalRing.residue w ⟨a⁻¹, hinv⟩ =
              (IsLocalRing.residue w ⟨a, ha⟩)⁻¹ := by
            apply eq_inv_of_mul_eq_one_left
            rw [← map_mul]
            have : (⟨a⁻¹, hinv⟩ : w) * ⟨a, ha⟩ = 1 := Subtype.ext (inv_mul_cancel₀ ha0)
            rw [this, map_one]
          rw [e]; exact h
    · have hinv : a⁻¹ ∈ w := (w.mem_or_inv_mem a).resolve_left ha
      refine Or.inr ⟨hinv, ?_⟩
      have hnu : ¬ IsUnit (⟨a⁻¹, hinv⟩ : w) := by
        rintro ⟨u, hu⟩
        apply ha
        have hua : ((u : w) : K) = a⁻¹ := by rw [hu]
        have e : ((u⁻¹ : wˣ) : w).1 * a⁻¹ = 1 := by
          rw [← hua]; exact_mod_cast congrArg Subtype.val u.inv_mul
        have : a = ((u⁻¹ : wˣ) : w).1 := by
          have := eq_inv_of_mul_eq_one_left e
          rw [inv_inv] at this; exact this.symm
        rw [this]; exact ((u⁻¹ : wˣ) : w).2
      rw [(IsLocalRing.residue_eq_zero_iff _).2 hnu]
      exact V.zero_mem

theorem compositeValuationSubring_mem (a : K) :
    a ∈ compositeValuationSubring w V ↔ ∃ h : a ∈ w, IsLocalRing.residue w ⟨a, h⟩ ∈ V := Iff.rfl

theorem compositeValuationSubring_lt (a : K) (ha : a ∈ w)
    (hV : V.valuation (IsLocalRing.residue w ⟨a, ha⟩) < 1) : (compositeValuationSubring w V).valuation a < 1 := by
  have hmem : a ∈ compositeValuationSubring w V := ⟨ha, (V.valuation_le_one_iff _).1 hV.le⟩
  have hle := ((compositeValuationSubring w V).valuation_le_one_iff a).2 hmem
  refine lt_of_le_of_ne hle fun h1 => ?_
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
  have hinv : a⁻¹ ∈ compositeValuationSubring w V := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, h1, inv_one]
  obtain ⟨hi, hri⟩ := hinv
  have e : IsLocalRing.residue w ⟨a⁻¹, hi⟩ * IsLocalRing.residue w ⟨a, ha⟩ = 1 := by
    rw [← map_mul]
    have : (⟨a⁻¹, hi⟩ : w) * ⟨a, ha⟩ = 1 := Subtype.ext (inv_mul_cancel₀ ha0)
    rw [this, map_one]
  have h2 := congrArg V.valuation e
  rw [map_mul, map_one] at h2
  have h3 : V.valuation (IsLocalRing.residue w ⟨a⁻¹, hi⟩) ≤ 1 := (V.valuation_le_one_iff _).2 hri
  have h4 : V.valuation (IsLocalRing.residue w ⟨a⁻¹, hi⟩) * V.valuation (IsLocalRing.residue w ⟨a, ha⟩) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left' h3) hV
  rw [h2] at h4
  exact lt_irrefl _ h4

end G
end PadicSections
