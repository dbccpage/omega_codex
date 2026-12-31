import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.ArchimedeanValueGroup

noncomputable section

namespace PadicSections
namespace K
namespace ValuationSeparation

open ArchimedeanValuationEventually

variable {Z Γ : Type} [Field Z] [LinearOrderedCommGroupWithZero Γ] {ι : Type}

theorem sep (hA : Arch Γ) (ν₀ : Valuation Z Γ) (ν : ι → Valuation Z Γ) (s : Finset ι)
    (hu : ∀ j ∈ s, ∃ u, ν₀ u < 1 ∧ 1 < ν j u) : ∃ u, ν₀ u < 1 ∧ ∀ j ∈ s, 1 < ν j u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨u, hu0, hus⟩ := ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))
    obtain ⟨u', hu'0, hu'j⟩ := hu j (Finset.mem_insert_self j s)
    by_cases hc : 1 < ν j u
    · refine ⟨u, hu0, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hc
      · exact hus i hi
    push Not at hc
    obtain ⟨N, hN⟩ := evAll s (fun i n => ν i u' < ν i u ^ n)
      (fun i hi => evGt hA (ν i u') (hus i hi))
    set n := max N 1
    have hn1 : n ≠ 0 := by omega
    refine ⟨u ^ n + u', ?_, fun i hi => ?_⟩
    · exact Valuation.map_add_lt _ (by rw [map_pow]; exact pow_lt_one₀ zero_le hu0 hn1) hu'0
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · have h1 : ν i (u ^ n) < ν i u' := by
          rw [map_pow]; exact lt_of_le_of_lt (pow_le_one' hc n) hu'j
        rw [Valuation.map_add_eq_of_lt_right _ h1]
        exact hu'j
      · have h1 : ν i u' < ν i (u ^ n) := by rw [map_pow]; exact hN i hi n (le_max_left _ _)
        rw [Valuation.map_add_eq_of_lt_left _ h1, map_pow]
        exact one_lt_pow' (hus i hi) hn1

theorem adjust (hA : Arch Γ) (ν₀ : Valuation Z Γ) (ν : ι → Valuation Z Γ) (s : Finset ι)
    (u : Z) (hu0 : ν₀ u < 1) (hus : ∀ j ∈ s, 1 < ν j u) (x : Z) (hx : x ≠ 0) :
    ∃ y, ν₀ y = ν₀ x ∧ ∀ j ∈ s, ν j y = 1 := by
  obtain ⟨N0, h0⟩ := evLt hA hu0 ((Valuation.ne_zero_iff ν₀).2 hx)
  obtain ⟨N1, h1⟩ := evAll s (fun j n => ν j x < ν j u ^ n) (fun j hj => evGt hA (ν j x) (hus j hj))
  set n := max (max N0 N1) 1
  have hn1 : n ≠ 0 := by omega
  set t := u ^ n
  have ht0 : ν₀ t < ν₀ x := by rw [map_pow]; exact h0 n (by omega)
  have ht1 : ν₀ t < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le hu0 hn1
  have hd0 : ν₀ (1 + t) = 1 := Valuation.map_one_add_of_lt _ ht1
  refine ⟨(x + t) / (1 + t), ?_, fun j hj => ?_⟩
  · rw [map_div₀, hd0, div_one, Valuation.map_add_eq_of_lt_left _ ht0]
  · have hjt : 1 < ν j t := by rw [map_pow]; exact one_lt_pow' (hus j hj) hn1
    have hjx : ν j x < ν j t := by rw [map_pow]; exact h1 j hj n (by omega)
    have e1 : ν j (1 + t) = ν j t :=
      Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hjt)
    have e2 : ν j (x + t) = ν j t := Valuation.map_add_eq_of_lt_right _ hjx
    have hne : ν j t ≠ 0 := ne_of_gt (lt_trans zero_lt_one hjt)
    rw [map_div₀, e1, e2, div_self hne]

end ValuationSeparation
end K
end PadicSections

end
