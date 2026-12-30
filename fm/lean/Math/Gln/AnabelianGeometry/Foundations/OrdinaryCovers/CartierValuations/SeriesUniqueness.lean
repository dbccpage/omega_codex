import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Implications

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem constantValueOneUnconditional_holds (q : ℕ) : ConstantValueOneUnconditional.{u} q := by
  intro k F _ _ _ _ _ _ _ V c hc
  have h1 : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap k F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  have h0 : 0 < V.1.valuation (algebraMap k F c) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]
    exact (map_ne_zero (algebraMap k F)).2 hc
  rw [map_inv₀, map_inv₀, inv_le_one₀ h0] at h2
  exact le_antisymm h1 h2

theorem localExpansionUniqueImplication_holds (q : ℕ) : LocalExpansionUniqueImplication.{u} q := by
  intro hVC k F _ _ _ _ _ hq hF V t ht h a b ha hb
  classical
  by_contra hne
  have hex : ∃ i, a i ≠ b i := by
    by_contra h'
    push_neg at h'
    exact hne (funext h')
  have hi₀ : a (Nat.find hex) ≠ b (Nat.find hex) := Nat.find_spec hex
  have hlt : ∀ i < Nat.find hex, a i = b i := fun i hi => by
    have := Nat.find_min hex hi
    push_neg at this
    exact this
  generalize Nat.find hex = i₀ at hi₀ hlt
  have htne : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have hD : (h - ∑ i ∈ Finset.range (i₀ + 1), algebraMap k F (b i) * t ^ i) -
      (h - ∑ i ∈ Finset.range (i₀ + 1), algebraMap k F (a i) * t ^ i) =
      algebraMap k F (a i₀ - b i₀) * t ^ i₀ := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have e : ∑ i ∈ Finset.range i₀, algebraMap k F (b i) * t ^ i =
        ∑ i ∈ Finset.range i₀, algebraMap k F (a i) * t ^ i :=
      Finset.sum_congr rfl (fun i hi => by rw [hlt i (Finset.mem_range.1 hi)])
    rw [e, map_sub]
    ring
  have hle : V.1.valuation (algebraMap k F (a i₀ - b i₀) * t ^ i₀) ≤ V.1.valuation t ^ (i₀ + 1) := by
    rw [← hD]
    exact Valuation.map_sub_le _ (hb (i₀ + 1)) (ha (i₀ + 1))
  rw [map_mul, map_pow, hVC k F hq hF V _ (sub_ne_zero.2 hi₀), one_mul, pow_succ] at hle
  have hpos : 0 < V.1.valuation t ^ i₀ := pow_pos (zero_lt_iff.2 htne) _
  have h1 : 1 ≤ V.1.valuation t := by
    have hle' : V.1.valuation t ^ i₀ * 1 ≤ V.1.valuation t ^ i₀ * V.1.valuation t := by
      rwa [mul_one]
    exact le_of_mul_le_mul_left hle' hpos
  exact absurd ht.1 (not_lt.2 h1)

theorem boundedPoleFormsSpanEqUnconditional_holds (q : ℕ) : BoundedPoleFormsSpanEqUnconditional.{u} q := by
  intro k F _ _ _ _ _ hq hF E ω
  unfold BoundedPoleForms
  constructor
  · intro hω
    induction hω using Submodule.span_induction with
    | mem x hx => exact hx
    | zero =>
      intro V t ht
      exact ⟨0, by simp, by simp⟩
    | add x y _ _ hx hy =>
      intro V t ht
      obtain ⟨a, ha', ha⟩ := hx V t ht
      obtain ⟨b, hb', hb⟩ := hy V t ht
      exact ⟨a + b, by rw [ha', hb', add_smul], Valuation.map_add_le _ ha hb⟩
    | smul c x _ hx =>
      intro V t ht
      obtain ⟨a, ha', ha⟩ := hx V t ht
      refine ⟨algebraMap k F c * a, by rw [ha', mul_smul, algebraMap_smul], ?_⟩
      rw [map_mul]
      exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans ha
  · intro h
    exact Submodule.subset_span h

end Z
end PadicSections
