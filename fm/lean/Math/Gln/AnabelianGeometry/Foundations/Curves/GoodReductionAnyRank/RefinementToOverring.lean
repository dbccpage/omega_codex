import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.Statements

noncomputable section

namespace PadicSections
namespace G

open B

private lemma mul_lt_one_of_le_one_of_lt_one_withZero {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a < 1)
    (hb : b ≤ 1) : b * a < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left' hb) ha

theorem exists_valuationSubring_refinement {K T : Type} [Field K] [Field T] (ι : K →+* T) (O O₁ : ValuationSubring K)
    (hle : O ≤ O₁) (w : ValuationSubring T) (hw : ∀ c, ι c ∈ w ↔ c ∈ O₁) :
    ∃ B : ValuationSubring T, B ≤ w ∧ (∀ x, w.valuation x < 1 → B.valuation x < 1) ∧
      (∀ c, ι c ∈ B ↔ c ∈ O) := by
  have hOw : ∀ c ∈ O, ι c ∈ w := fun c hc => (hw c).2 (hle hc)
  have hm : ∀ c, w.valuation (ι c) < 1 → c ∈ O ∧ O.valuation c < 1 := by
    intro c hc
    by_cases c0 : c = 0
    · subst c0; exact ⟨O.zero_mem, by simp⟩
    have hinv : c⁻¹ ∉ O₁ := by
      intro h
      have h2 : w.valuation (ι c⁻¹) ≤ 1 := (w.valuation_le_one_iff _).2 ((hw _).2 h)
      have h3 : w.valuation (ι c⁻¹) * w.valuation (ι c) < 1 := mul_lt_one_of_le_one_of_lt_one_withZero hc h2
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ c0, map_one, map_one] at h3
      exact lt_irrefl _ h3
    have hinvO : c⁻¹ ∉ O := fun h => hinv (hle h)
    have hcO : c ∈ O := (O.mem_or_inv_mem c).resolve_right hinvO
    refine ⟨hcO, lt_of_le_of_ne ((O.valuation_le_one_iff c).2 hcO) fun h1 => hinvO ?_⟩
    rw [← O.valuation_le_one_iff, map_inv₀, h1, inv_one]
  let R : Subring T :=
    { carrier := {x | x ∈ w ∧ ∃ c ∈ O, w.valuation (x - ι c) < 1}
      zero_mem' := ⟨w.zero_mem, 0, O.zero_mem, by simp⟩
      one_mem' := ⟨w.one_mem, 1, O.one_mem, by simp⟩
      add_mem' := by
        rintro x y ⟨hx, c, hc, hxc⟩ ⟨hy, c', hc', hyc⟩
        refine ⟨w.add_mem _ _ hx hy, c + c', O.add_mem _ _ hc hc', ?_⟩
        have : x + y - ι (c + c') = (x - ι c) + (y - ι c') := by rw [map_add]; ring
        rw [this]; exact Valuation.map_add_lt _ hxc hyc
      mul_mem' := by
        rintro x y ⟨hx, c, hc, hxc⟩ ⟨hy, c', hc', hyc⟩
        refine ⟨w.mul_mem _ _ hx hy, c * c', O.mul_mem _ _ hc hc', ?_⟩
        have : x * y - ι (c * c') = x * (y - ι c') + ι c' * (x - ι c) := by rw [map_mul]; ring
        rw [this]
        refine Valuation.map_add_lt _ ?_ ?_
        · rw [map_mul]; exact mul_lt_one_of_le_one_of_lt_one_withZero hyc ((w.valuation_le_one_iff _).2 hx)
        · rw [map_mul]; exact mul_lt_one_of_le_one_of_lt_one_withZero hxc ((w.valuation_le_one_iff _).2 (hOw c' hc'))
      neg_mem' := by
        rintro x ⟨hx, c, hc, hxc⟩
        refine ⟨w.neg_mem _ hx, -c, O.neg_mem _ hc, ?_⟩
        have : -x - ι (-c) = -(x - ι c) := by rw [map_neg]; ring
        rw [this, Valuation.map_neg]; exact hxc }
  let I : Ideal R :=
    { carrier := {x | ∃ c ∈ O, O.valuation c < 1 ∧ w.valuation ((x : T) - ι c) < 1}
      zero_mem' := ⟨0, O.zero_mem, by simp, by simp⟩
      add_mem' := by
        rintro x y ⟨c, hc, hc1, hxc⟩ ⟨c', hc', hc1', hyc⟩
        refine ⟨c + c', O.add_mem _ _ hc hc', Valuation.map_add_lt _ hc1 hc1', ?_⟩
        have : ((x + y : R) : T) - ι (c + c') = ((x : T) - ι c) + ((y : T) - ι c') := by
          rw [map_add]; push_cast; ring
        rw [this]; exact Valuation.map_add_lt _ hxc hyc
      smul_mem' := by
        rintro ⟨r, hr, d, hd, hrd⟩ x ⟨c, hc, hc1, hxc⟩
        refine ⟨d * c, O.mul_mem _ _ hd hc, ?_, ?_⟩
        · rw [map_mul]; exact mul_lt_one_of_le_one_of_lt_one_withZero hc1 ((O.valuation_le_one_iff _).2 hd)
        have : ((⟨r, hr, d, hd, hrd⟩ : R) • x : R) = r * (x : T) := rfl
        rw [this]
        have : r * (x : T) - ι (d * c) = r * ((x : T) - ι c) + ι c * (r - ι d) := by rw [map_mul]; ring
        rw [this]
        refine Valuation.map_add_lt _ ?_ ?_
        · rw [map_mul]; exact mul_lt_one_of_le_one_of_lt_one_withZero hxc ((w.valuation_le_one_iff _).2 hr)
        · rw [map_mul]; exact mul_lt_one_of_le_one_of_lt_one_withZero hrd ((w.valuation_le_one_iff _).2 (hOw c hc)) }
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : R) ∈ I := h ▸ Submodule.mem_top
    obtain ⟨c, hc, hc1, h1c⟩ := h1
    have h2 : w.valuation (ι (1 - c)) < 1 := by
      rw [map_sub, map_one]; simpa using h1c
    obtain ⟨-, h3⟩ := hm _ h2
    have h4 : O.valuation (c + (1 - c)) < 1 := Valuation.map_add_lt _ hc1 h3
    rw [add_sub_cancel, map_one] at h4
    exact lt_irrefl _ h4
  obtain ⟨B, hRB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hmB : ∀ x, w.valuation x < 1 → B.valuation x < 1 := by
    intro x hx
    have hxw : x ∈ w := (w.valuation_le_one_iff x).1 hx.le
    have hxR : x ∈ R := ⟨hxw, 0, O.zero_mem, by simpa using hx⟩
    have hxI : (⟨x, hxR⟩ : R) ∈ I := ⟨0, O.zero_mem, by simp, by simpa using hx⟩
    exact (B.mem_nonunits_iff).1 (hIB ⟨_, hxI, rfl⟩)
  refine ⟨B, ?_, hmB, ?_⟩
  · intro x hxB
    by_contra hxw
    have hx0 : x ≠ 0 := fun h => hxw (h ▸ w.zero_mem)
    have h1 : w.valuation x⁻¹ < 1 := by
      have := (w.mem_or_inv_mem x).resolve_left hxw
      refine lt_of_le_of_ne ((w.valuation_le_one_iff _).2 this) fun he => hxw ?_
      rw [← w.valuation_le_one_iff]
      rw [map_inv₀] at he
      rw [inv_eq_one] at he; rw [he]
    have h2 := mul_lt_one_of_le_one_of_lt_one_withZero (hmB _ h1) ((B.valuation_le_one_iff x).2 hxB)
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one] at h2
    exact lt_irrefl _ h2
  · intro c
    constructor
    · intro hcB
      by_contra hcO
      have c0 : c ≠ 0 := fun h => hcO (h ▸ O.zero_mem)
      have hci : c⁻¹ ∈ O := (O.mem_or_inv_mem c).resolve_left hcO
      have hci1 : O.valuation c⁻¹ < 1 := by
        refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hci) fun he => hcO ?_
        rw [map_inv₀, inv_eq_one] at he
        rw [← O.valuation_le_one_iff, he]
      have hR : ι c⁻¹ ∈ R := ⟨hOw _ hci, c⁻¹, hci, by simp⟩
      have hIc : (⟨ι c⁻¹, hR⟩ : R) ∈ I := ⟨c⁻¹, hci, hci1, by simp⟩
      have h1 : B.valuation (ι c⁻¹) < 1 := (B.mem_nonunits_iff).1 (hIB ⟨_, hIc, rfl⟩)
      have h2 := mul_lt_one_of_le_one_of_lt_one_withZero h1 ((B.valuation_le_one_iff _).2 hcB)
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ c0, map_one, map_one] at h2
      exact lt_irrefl _ h2
    · intro hc
      exact hRB ⟨hOw c hc, c, hc, by simp⟩

theorem inertiaConditionCoarsening_holds : InertiaConditionCoarsening := by
  intro l n k₁ L A _ _ _ _ _ S O O₁ hle hIn w hw σ hσ hres
  obtain ⟨B, hBw, hmB, hB⟩ := exists_valuationSubring_refinement
    ((algebraMap L (twT k₁ L A l (Set.range S))).comp (algebraMap k₁ L)) O O₁ hle w hw
  refine hIn B hB σ ?_ ?_
  · intro y
    constructor
    · intro hy
      have hyw : y ∈ w := (hσ y).1 (hBw hy)
      have h1 := hmB _ (hres y hyw)
      have h2 : σ y - (σ y - y) ∈ B := B.sub_mem hy ((B.valuation_le_one_iff _).1 h1.le)
      simpa using h2
    · intro hy
      have hyw : y ∈ w := hBw hy
      have h1 := hmB _ (hres y hyw)
      have h2 : y + (σ y - y) ∈ B := B.add_mem _ _ hy ((B.valuation_le_one_iff _).1 h1.le)
      simpa using h2
  · intro y hy
    exact hmB _ (hres y (hBw hy))

end G
end PadicSections
