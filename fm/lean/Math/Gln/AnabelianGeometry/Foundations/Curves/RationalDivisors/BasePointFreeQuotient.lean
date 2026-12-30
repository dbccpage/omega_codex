import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections.G.DiscreteValuationCharacterization

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem mem_iff (D : HDiv k F) (f : F) : f ∈ LSp D ↔ InL D f := by
  constructor
  · intro hf
    unfold LSp at hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => intro V t _; simp
    | add x y _ _ hx hy =>
      intro V t ht
      exact le_trans (V.1.valuation.map_add x y) (max_le (hx V t ht) (hy V t ht))
    | smul c x _ hx =>
      intro V t ht
      have hc : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
      rw [Algebra.smul_def, map_mul]
      exact le_trans (mul_le_of_le_one_left' hc) (hx V t ht)
  · intro hf
    exact Submodule.subset_span hf

theorem discr (V : HPlace k F) {t x : F} (ht : IsUnif V t) (m : ℤ)
    (h1 : V.1.valuation t ^ (m + 1) < V.1.valuation x) (h2 : V.1.valuation x ≤ V.1.valuation t ^ m) :
    V.1.valuation x = V.1.valuation t ^ m := by
  have h0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  set y := x * t ^ (-m) with hy
  have hvy : V.1.valuation y = V.1.valuation x * (V.1.valuation t ^ m)⁻¹ := by
    rw [hy, map_mul, map_zpow₀, zpow_neg]
  have hpos : (0 : _) < V.1.valuation t ^ m := zero_lt_iff.2 (zpow_ne_zero _ h0)
  have hle : V.1.valuation y ≤ 1 := by
    rw [hvy]
    exact (mul_inv_le_iff₀ hpos).2 (by rw [one_mul]; exact h2)
  have hgt : V.1.valuation t < V.1.valuation y := by
    rw [hvy, lt_mul_inv_iff₀ hpos, ← zpow_one_add₀ h0, add_comm]
    exact h1
  rcases lt_or_eq_of_le hle with hl | he
  · exact absurd (ht.2 y hl) (not_le.2 hgt)
  · rw [hvy] at he
    have := (mul_inv_eq_one₀ (zpow_ne_zero m h0)).1 he
    exact this


theorem char {D₁ D₂ : HDiv k F} {n : ℕ} {h : Fin n → F} (hh : ∀ i, h i ∈ LSp D₂)
    (hb : ∀ V : HPlace k F, ∃ i, h i ∉ LSp (D₂ - Finsupp.single V 1)) (f : F) :
    f ∈ LSp (D₁ - D₂) ↔ ∀ i, f * h i ∈ LSp D₁ := by
  constructor
  · intro hf i
    rw [mem_iff] at hf ⊢
    have hi := (mem_iff _ _).1 (hh i)
    intro V t ht
    have h0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
    rw [map_mul]
    calc V.1.valuation f * V.1.valuation (h i)
        ≤ V.1.valuation t ^ (-((D₁ - D₂) V)) * V.1.valuation t ^ (-(D₂ V)) :=
          mul_le_mul' (hf V t ht) (hi V t ht)
      _ = V.1.valuation t ^ (-(D₁ V)) := by
          rw [← zpow_add₀ h0, Finsupp.sub_apply]; congr 1; ring
  · intro hf
    rw [mem_iff]
    intro V t ht
    have h0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
    obtain ⟨i, hni⟩ := hb V
    rw [mem_iff] at hni
    simp only [InL, not_forall, not_le] at hni
    obtain ⟨W, s, hs, hlt⟩ := hni
    have hi := (mem_iff _ _).1 (hh i)
    by_cases hW : W = V
    · subst hW
      have hst : W.1.valuation s = W.1.valuation t :=
        le_antisymm (ht.2 s hs.1) (hs.2 t ht.1)
      rw [Finsupp.sub_apply, Finsupp.single_eq_same, hst] at hlt
      have hle := hi W t ht
      have heq : W.1.valuation (h i) = W.1.valuation t ^ (-(D₂ W)) :=
        discr W ht (-(D₂ W)) (by convert hlt using 2; ring) hle
      have hfi := (mem_iff _ _).1 (hf i) W t ht
      rw [map_mul, heq] at hfi
      have hpos : (0 : _) < W.1.valuation t ^ (-(D₂ W)) := zero_lt_iff.2 (zpow_ne_zero _ h0)
      rw [Finsupp.sub_apply]
      have := (le_mul_inv_iff₀ hpos).2 hfi
      rw [← zpow_neg, ← zpow_add₀ h0] at this
      convert this using 2; ring
    · exfalso
      have := hi W s hs
      rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hW, sub_zero] at hlt
      exact absurd this (not_le.2 hlt)

end PadicSections.G.DiscreteValuationCharacterization
