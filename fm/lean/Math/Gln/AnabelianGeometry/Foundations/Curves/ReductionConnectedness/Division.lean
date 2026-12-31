import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ValueGroupSeparable

noncomputable section

namespace PadicSections
namespace G

theorem valuation_algebraMap_le_of_comap_eq {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (W : ValuationSubring L) (hW : W.comap (algebraMap k₁ L) = O)
    (a b : k₁) (h : O.valuation a ≤ O.valuation b) :
    W.valuation (algebraMap k₁ L a) ≤ W.valuation (algebraMap k₁ L b) := by
  by_cases hb : b = 0
  · subst hb
    rw [map_zero, le_zero_iff, Valuation.zero_iff] at h
    subst h; simp
  have hbv : O.valuation b ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact hb
  have hab : a / b ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 hbv)]; exact h
  have hW1 : algebraMap k₁ L (a / b) ∈ W := by
    rw [← hW] at hab; exact ValuationSubring.mem_comap.1 hab
  have e : algebraMap k₁ L a = algebraMap k₁ L (a / b) * algebraMap k₁ L b := by
    rw [← map_mul, div_mul_cancel₀ a hb]
  rw [e, map_mul]
  exact mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 hW1)

theorem GrdNineCDiv_holds : ZeroReductionDivisible := by
  intro k₁ L _ _ _ p O z hS hR ι _ Wv Fb _ _ res hD x hx hres
  have := hS.1
  have hsep := hS.2.2.2.2.2.2
  have hlt : ∀ i, (Wv i).valuation x < 1 := fun i =>
    ((hD.2.2.2 i).2.1 ⟨x, hx _ (hD.2.1 i)⟩).1 (hres i _)
  have hπ₀ : ∃ π : O, π ∈ IsLocalRing.maximalIdeal O ∧ π ≠ 0 := by
    obtain ⟨t, ht⟩ : ∃ t : k₁, t ∉ O := by
      by_contra hc
      push Not at hc
      exact hR.1 (eq_top_iff.2 fun t _ => hc t)
    have ht0 : t ≠ 0 := by rintro rfl; exact ht O.zero_mem
    have hti : t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left ht
    refine ⟨⟨t⁻¹, hti⟩, ?_, ?_⟩
    · rw [ValuationSubring.valuation_lt_one_iff]
      have h1 : 1 < O.valuation t := by
        rw [← not_le, O.valuation_le_one_iff]; exact ht
      show O.valuation t⁻¹ < 1
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h1
    · intro h
      have : (t⁻¹ : k₁) = 0 := congrArg Subtype.val h
      exact ht0 (inv_eq_zero.1 this)
  obtain ⟨π₀, hπ₀m, hπ₀0⟩ := hπ₀
  by_cases hx0 : x = 0
  · exact ⟨π₀, hπ₀m, hπ₀0, 0, fun W _ => W.zero_mem, by simp [hx0]⟩
  have hb : ∀ i, ∃ β : k₁, (Wv i).valuation x = (Wv i).valuation (algebraMap k₁ L β) :=
    fun i => GrdNineCDivV2_holds O z (Wv i) (hD.2.1 i) hsep x hx0
  choose b hb using hb
  by_cases hne : Nonempty ι
  swap
  · have hπ₀k : algebraMap k₁ L (π₀ : k₁) ≠ 0 := by
      rw [Ne, map_eq_zero]; intro h; exact hπ₀0 (Subtype.ext h)
    refine ⟨π₀, hπ₀m, hπ₀0, x / algebraMap k₁ L (π₀ : k₁), fun W hW => ?_, by field_simp⟩
    obtain ⟨i, -⟩ := hD.2.2.1 W hW
    exact (hne ⟨i⟩).elim
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun i => O.valuation (b i))
    Finset.univ_nonempty
  have hbj0 : (Wv j).valuation (algebraMap k₁ L (b j)) ≠ 0 := by
    rw [← hb j, Ne, Valuation.zero_iff]; exact hx0
  have hbjk : algebraMap k₁ L (b j) ≠ 0 := by
    intro h; rw [h, map_zero] at hbj0; exact hbj0 rfl
  have hbjlt : O.valuation (b j) < 1 := by
    by_contra h
    push Not at h
    have := valuation_algebraMap_le_of_comap_eq O (Wv j) (hD.2.1 j).1 1 (b j) (by rw [map_one]; exact h)
    rw [map_one, map_one] at this
    exact (not_lt.2 this) (hb j ▸ hlt j)
  have hbjO : b j ∈ O := (O.valuation_le_one_iff _).1 hbjlt.le
  refine ⟨⟨b j, hbjO⟩, (ValuationSubring.valuation_lt_one_iff O _).2 hbjlt, ?_,
    x / algebraMap k₁ L (b j), fun W hW => ?_, by field_simp⟩
  · intro h
    have : b j = 0 := congrArg Subtype.val h
    exact hbjk (by rw [this, map_zero])
  · obtain ⟨i, rfl⟩ := hD.2.2.1 W hW
    rw [← (Wv i).valuation_le_one_iff, map_div₀, hb i]
    have hpos : 0 < (Wv i).valuation (algebraMap k₁ L (b j)) := by
      rw [zero_lt_iff, Ne, Valuation.zero_iff]; exact hbjk
    rw [div_le_one₀ hpos]
    exact valuation_algebraMap_le_of_comap_eq O (Wv i) (hD.2.1 i).1 _ _ (hj i (Finset.mem_univ i))

end G
end PadicSections
