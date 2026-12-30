import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Constants

noncomputable section

open Classical

namespace PadicSections.G.DivisorPullbackUniqueness

open PadicSections.B PadicSections.G.ZarhinThetaJacobians

variable {k F E F' : Type} [Field k] [Field F] [Field E] [Field F'] [Algebra k F] [Algebra k E]
  [Algebra k F']

theorem unif_ne_zero {L : Type} [Field L] [Algebra k L] (V : HPlace k L) {t : L}
    (ht : IsUnif V t) : t ≠ 0 := by
  rintro rfl
  apply V.2.2
  ext x
  simp only [ValuationSubring.mem_top, iff_true]
  by_contra hx
  have hv : 1 < V.1.valuation x := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hx
  have h1 : V.1.valuation x⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hv
  have h2 := ht.2 x⁻¹ h1
  rw [map_zero, le_zero_iff, Valuation.zero_iff, inv_eq_zero] at h2
  exact hx (h2 ▸ V.1.zero_mem)

theorem isPullback_divisor_sub {a : F →ₐ[k] E} {X Y : HDiv k F} {X' Y' : HDiv k E} (hX : IsDivisorPullback₂ a X X')
    (hY : IsDivisorPullback₂ a Y Y') : IsDivisorPullback₂ a (X - Y) (X' - Y') := by
  intro W V t u hW ht hu
  have h1 := hX W V t u hW ht hu
  have h2 := hY W V t u hW ht hu
  have hu0 : W.1.valuation u ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact unif_ne_zero W hu
  have ht0 : W.1.valuation (a t) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    intro h0
    exact unif_ne_zero V ht (a.toRingHom.injective (h0.trans (map_zero _).symm))
  simp only [Finsupp.coe_sub, Pi.sub_apply]
  rw [zpow_sub₀ ht0, zpow_sub₀ hu0, h1, h2]

theorem isDivisorPushforward_sub {b : F' →ₐ[k] E} {X Y : HDiv k E} {X'' Y'' : HDiv k F'} (hX : IsDivisorPushforward b X X'')
    (hY : IsDivisorPushforward b Y Y'') : IsDivisorPushforward b (X - Y) (X'' - Y'') := by
  intro V
  rw [Finsupp.coe_sub, Pi.sub_apply, hX V, hY V, Finsupp.sum_sub_index]
  intro W n m
  split_ifs <;> simp

theorem Ph_right_unique {b : F' →ₐ[k] E} {X : HDiv k E} {A B : HDiv k F'} (hA : IsDivisorPushforward b X A)
    (hB : IsDivisorPushforward b X B) : A = B := by
  ext V; rw [hA V, hB V]

theorem zpow_inj {G : Type} [LinearOrderedCommGroupWithZero G] {x : G} (h0 : x ≠ 0)
    (h1 : x < 1) {m n : ℤ} (h : x ^ m = x ^ n) : m = n := by
  lift x to Gˣ using (isUnit_iff_ne_zero.mpr h0)
  have h' : x ^ m = x ^ n := by
    apply Units.ext; push_cast; exact h
  have h1' : x < 1 := by exact_mod_cast h1
  exact (zpow_right_strictAnti h1').injective h'

theorem Pu_right_unique {a : F →ₐ[k] E} (hE : ∀ W : HPlace k E, ∃ u, IsUnif W u)
    (hF : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hl : ∀ W : HPlace k E, ∃ V : HPlace k F, W.1.comap a.toRingHom = V.1) {X : HDiv k F}
    {A B : HDiv k E} (hA : IsDivisorPullback₂ a X A) (hB : IsDivisorPullback₂ a X B) : A = B := by
  ext W
  obtain ⟨V, hV⟩ := hl W
  obtain ⟨u, hu⟩ := hE W
  obtain ⟨t, ht⟩ := hF V
  have h := (hA W V t u hV ht hu).symm.trans (hB W V t u hV ht hu)
  have hu0 : W.1.valuation u ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact unif_ne_zero W hu
  exact zpow_inj hu0 hu.1 h

end PadicSections.G.DivisorPullbackUniqueness
