import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.Defs

noncomputable section

namespace PadicSections
namespace G

open B

theorem valuation_lt_one_iff_mem_and_inv_notMem₅ {K : Type} [Field K] (A : ValuationSubring K) (a : K) (ha : a ≠ 0) :
    A.valuation a < 1 ↔ a ∈ A ∧ a⁻¹ ∉ A := by
  constructor
  · intro h
    refine ⟨(A.valuation_le_one_iff a).1 h.le, fun hi => ?_⟩
    have hA : a ∈ A := (A.valuation_le_one_iff a).1 h.le
    let w : Aˣ := ⟨⟨a, hA⟩, ⟨a⁻¹, hi⟩, Subtype.ext (mul_inv_cancel₀ ha), Subtype.ext (inv_mul_cancel₀ ha)⟩
    have h1 := A.valuation_unit w
    have h2 : ((w : A) : K) = a := rfl
    rw [h2] at h1
    rw [h1] at h
    exact lt_irrefl _ h
  · rintro ⟨hA, hi⟩
    rcases A.valuation_lt_one_or_eq_one ⟨a, hA⟩ with h | h
    · exact h
    · exfalso
      apply hi
      rw [← A.valuation_le_one_iff, map_inv₀]
      have h' : A.valuation a = 1 := h
      rw [h', inv_one]

variable {F Fb : Type} [Field F] [Field Fb] (W : ValuationSubring F) (res : W →+* Fb)

theorem reduction_mul_reduction_inv (d : F) (hd : d ∈ W) (hi : d⁻¹ ∈ W) (hne : d ≠ 0) :
    res ⟨d, hd⟩ * res ⟨d⁻¹, hi⟩ = 1 := by
  rw [← map_mul, ← map_one res]
  congr 1
  exact Subtype.ext (mul_inv_cancel₀ hne)

theorem reduction_inv_of_valuation_eq_one (d : F) (hd : d ∈ W) (hd1 : W.valuation d = 1) :
    ∃ h : d⁻¹ ∈ W, res ⟨d⁻¹, h⟩ = (res ⟨d, hd⟩)⁻¹ := by
  have h : d⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, hd1, inv_one])
  have hne : d ≠ 0 := fun h0 => by rw [h0, map_zero] at hd1; exact zero_ne_one hd1
  exact ⟨h, (inv_eq_of_mul_eq_one_right (reduction_mul_reduction_inv W res d hd h hne)).symm⟩

def reductionPreimageSubring (x : ValuationSubring Fb) : Subring F :=
  (x.toSubring.comap res).map W.subtype

theorem mem_reductionPreimageSubring_iff (x : ValuationSubring Fb) (a : F) :
    a ∈ reductionPreimageSubring W res x ↔ ∃ h : a ∈ W, res ⟨a, h⟩ ∈ x := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b.2, hb⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨a, h⟩, hx, rfl⟩

variable (hker : ∀ a : W, res a = 0 ↔ W.valuation (a : F) < 1)

include hker in
theorem valuation_eq_one_of_res_ne_zero (a : F) (ha : a ∈ W) (hr : res ⟨a, ha⟩ ≠ 0) : W.valuation a = 1 := by
  rcases W.valuation_lt_one_or_eq_one ⟨a, ha⟩ with h | h
  · exact absurd ((hker ⟨a, ha⟩).2 h) hr
  · exact h

include hker in
def reductionPreimageValuationRing (x : ValuationSubring Fb) : ValuationSubring F where
  toSubring := reductionPreimageSubring W res x
  mem_or_inv_mem' a := by
    change a ∈ reductionPreimageSubring W res x ∨ a⁻¹ ∈ reductionPreimageSubring W res x
    rw [mem_reductionPreimageSubring_iff, mem_reductionPreimageSubring_iff]
    by_cases ha : a ∈ W
    · by_cases hr : res ⟨a, ha⟩ = 0
      · exact Or.inl ⟨ha, by rw [hr]; exact x.zero_mem⟩
      · obtain ⟨hi, he⟩ := reduction_inv_of_valuation_eq_one W res a ha (valuation_eq_one_of_res_ne_zero W res hker a ha hr)
        rcases x.mem_or_inv_mem (res ⟨a, ha⟩) with h | h
        · exact Or.inl ⟨ha, h⟩
        · exact Or.inr ⟨hi, by rw [he]; exact h⟩
    · have ha0 : a ≠ 0 := fun h0 => ha (h0 ▸ W.zero_mem)
      have hi : a⁻¹ ∈ W := (W.mem_or_inv_mem a).resolve_left ha
      have hlt : W.valuation a⁻¹ < 1 :=
        (valuation_lt_one_iff_mem_and_inv_notMem₅ W a⁻¹ (inv_ne_zero ha0)).2 ⟨hi, by rw [inv_inv]; exact ha⟩
      have hr : res ⟨a⁻¹, hi⟩ = 0 := (hker ⟨a⁻¹, hi⟩).2 hlt
      exact Or.inr ⟨hi, by rw [hr]; exact x.zero_mem⟩

theorem reductionPreimageValuationRing_mem (x : ValuationSubring Fb) (a : F) :
    a ∈ reductionPreimageValuationRing W res hker x ↔ ∃ h : a ∈ W, res ⟨a, h⟩ ∈ x :=
  mem_reductionPreimageSubring_iff W res x a

theorem reductionPreimageValuationRing_lt (hs : Function.Surjective res) (x : ValuationSubring Fb) (hx : x ≠ ⊤) :
    reductionPreimageValuationRing W res hker x < W := by
  rw [SetLike.lt_iff_le_and_exists]
  refine ⟨fun a ha => ((reductionPreimageValuationRing_mem W res hker x a).1 ha).1, ?_⟩
  obtain ⟨y, hy⟩ : ∃ y : Fb, y ∉ x := by
    by_contra h
    exact hx (eq_top_iff.2 fun y _ => not_not.1 fun hy => h ⟨y, hy⟩)
  obtain ⟨a, rfl⟩ := hs y
  refine ⟨a, a.2, fun h => ?_⟩
  obtain ⟨h1, h2⟩ := (reductionPreimageValuationRing_mem W res hker x a).1 h
  exact hy h2

theorem reductionPreimageValuationRing_valuation_lt_one_iff (x : ValuationSubring Fb) (d : F) (hd : d ∈ W) :
    (reductionPreimageValuationRing W res hker x).valuation d < 1 ↔ x.valuation (res ⟨d, hd⟩) < 1 := by
  by_cases hr : res ⟨d, hd⟩ = 0
  · rw [hr, map_zero]
    simp only [zero_lt_one, iff_true]
    by_cases hd0 : d = 0
    · rw [hd0, map_zero]; exact zero_lt_one
    rw [valuation_lt_one_iff_mem_and_inv_notMem₅ _ d hd0, reductionPreimageValuationRing_mem, reductionPreimageValuationRing_mem]
    refine ⟨⟨hd, by rw [hr]; exact x.zero_mem⟩, ?_⟩
    rintro ⟨hi, hix⟩
    have := reduction_mul_reduction_inv W res d hd hi hd0
    rw [hr, zero_mul] at this
    exact zero_ne_one this
  have hd0 : d ≠ 0 := fun h0 => hr (by
    have : (⟨d, hd⟩ : W) = 0 := Subtype.ext h0
    rw [this, map_zero])
  obtain ⟨hi, he⟩ := reduction_inv_of_valuation_eq_one W res d hd (valuation_eq_one_of_res_ne_zero W res hker d hd hr)
  rw [valuation_lt_one_iff_mem_and_inv_notMem₅ _ d hd0, valuation_lt_one_iff_mem_and_inv_notMem₅ _ _ hr, reductionPreimageValuationRing_mem,
    reductionPreimageValuationRing_mem]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h2, fun h4 => h3 ⟨hi, by rw [he]; exact h4⟩⟩
  · rintro ⟨h2, h3⟩
    exact ⟨⟨hd, h2⟩, fun ⟨h5, h6⟩ => h3 (by rw [← he]; exact h6)⟩

end G
end PadicSections
