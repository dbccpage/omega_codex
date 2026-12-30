import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.RamificationIndex

noncomputable section

namespace PadicSections
namespace H
namespace YFixQuotA3

open PadicSections.B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem val_pos {V : HPlace K F} {t : F} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  lt_of_le_of_ne zero_le (Voc_unif_ne_zero V ht).symm

theorem arith_neg (a b : ℤ) (r : ℕ) (hb : b < 0) (hr : a.natAbs + 1 ≤ r) : b * r < a := by
  have h1 : -a ≤ (a.natAbs : ℤ) := by omega
  have h2 : (a.natAbs : ℤ) + 1 ≤ r := by omega
  have h3 : (b + 1) * (r : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
  nlinarith

theorem arch_big (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv K F, IsDivOf K F f D) {V : HPlace K F}
    {t : F} (ht : IsUnif V t) {y z : F} (hy : y ≠ 0) (hz : 1 < V.1.valuation z) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → V.1.valuation y < V.1.valuation z ^ r := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  obtain ⟨Dy, hDy⟩ := hD y hy
  obtain ⟨Dz, hDz⟩ := hD z hz0
  have h0 := val_pos ht
  have hb : Dz V < 0 := by
    by_contra hb0
    rw [not_lt] at hb0
    have : V.1.valuation t ^ Dz V ≤ V.1.valuation t ^ (0 : ℤ) :=
      zpow_le_zpow_right_of_le_one₀ h0 ht.1.le hb0
    rw [zpow_zero, ← hDz V t ht] at this
    exact absurd hz (not_lt.2 this)
  refine ⟨(Dy V).natAbs + 1, fun r hr => ?_⟩
  rw [hDy V t ht, hDz V t ht, ← zpow_natCast, ← zpow_mul]
  exact zpow_lt_zpow_right_of_lt_one₀ h0 ht.1 (arith_neg _ _ r hb hr)

theorem uniform {ι : Type} (T : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ i ∈ T, ∃ R : ℕ, ∀ r : ℕ, R ≤ r → P i r) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∀ i ∈ T, P i r := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a T _ ih =>
    obtain ⟨R1, hR1⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨R2, hR2⟩ := h a (Finset.mem_insert_self a T)
    refine ⟨max R1 R2, fun r hr i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hR2 r (le_of_max_le_right hr)
    · exact hR1 r (le_of_max_le_left hr) i hi

theorem eq_of_le (hU : ∀ V : HPlace K F, ∃ t : F, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv K F, IsDivOf K F f D) {V W : HPlace K F}
    (h : V.1 ≤ W.1) : V = W := by
  apply Subtype.ext
  apply le_antisymm h
  intro w hw
  by_contra hwV
  apply W.2.2
  rw [eq_top_iff]
  intro a _
  by_cases ha : a = 0
  · rw [ha]; exact W.1.zero_mem
  have hw0 : w ≠ 0 := fun h0 => hwV (h0 ▸ V.1.zero_mem)
  obtain ⟨t, ht⟩ := hU V
  have hw1 : 1 < V.1.valuation w := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hwV
  obtain ⟨R, hR⟩ := arch_big hD ht ha hw1
  have hpos : 0 < V.1.valuation w ^ R :=
    pow_pos (lt_of_le_of_ne zero_le (by rw [Ne, eq_comm, Valuation.zero_iff]; exact hw0)) R
  have h1 : a / w ^ R ∈ V.1 := by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow]
    exact (div_le_one₀ hpos).2 (hR R le_rfl).le
  have e : a = a / w ^ R * w ^ R := by
    rw [div_mul_cancel₀ a (pow_ne_zero R hw0)]
  rw [e]
  exact W.1.mul_mem _ _ (h h1) (W.1.pow_mem hw R)

theorem sep (hU : ∀ V : HPlace K F, ∃ t : F, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv K F, IsDivOf K F f D) {V W : HPlace K F} (hne : V ≠ W) :
    ∃ x : F, V.1.valuation x < 1 ∧ 1 < W.1.valuation x := by
  have h1 : ¬ V.1 ≤ W.1 := fun h => hne (eq_of_le hU hD h)
  have h2 : ¬ W.1 ≤ V.1 := fun h => hne (eq_of_le hU hD h).symm
  obtain ⟨y1, hy1V, hy1W⟩ := SetLike.not_le_iff_exists.1 h1
  obtain ⟨y2, hy2W, hy2V⟩ := SetLike.not_le_iff_exists.1 h2
  have hV2 : 1 < V.1.valuation y2 := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hy2V
  have hW1 : 1 < W.1.valuation y1 := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hy1W
  have hV1 : V.1.valuation y1 ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).2 hy1V
  have hW2 : W.1.valuation y2 ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).2 hy2W
  have hy20 : y2 ≠ 0 := fun h0 => hy2V (h0 ▸ V.1.zero_mem)
  have hW2p : 0 < W.1.valuation y2 :=
    lt_of_le_of_ne zero_le (by rw [Ne, eq_comm, Valuation.zero_iff]; exact hy20)
  refine ⟨y1 / y2, ?_, ?_⟩
  · rw [map_div₀]
    exact (div_lt_one₀ (lt_trans zero_lt_one hV2)).2 (lt_of_le_of_lt hV1 hV2)
  · rw [map_div₀]
    exact (one_lt_div₀ hW2p).2 (lt_of_le_of_lt hW2 hW1)

end YFixQuotA3
end H
end PadicSections
