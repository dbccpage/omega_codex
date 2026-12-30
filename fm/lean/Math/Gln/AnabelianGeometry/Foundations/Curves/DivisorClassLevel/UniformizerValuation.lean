import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.Part03

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem functionDivisor_apply_eq_of_isDivOf {κ F : Type} [Field κ] [Field F] [Algebra κ F] (hF : B.IsFunField κ F) {G : F}
    (hG0 : G ≠ 0) {D : B.HDiv κ F} (hD : B.IsDivOf κ F G D) (x : B.HPlace κ F) :
    dvF κ G x = D x := by
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₃ hF x
  have h1 := valuation_unif_pos_and_lt_one x ht
  apply zpow_right_injective₀ h1.1 (ne_of_lt h1.2)
  simp only
  rw [← valuation_eq_uniformizer_zpow_functionDivisor hF x hG0 ht, hD x t ht]

theorem sum_single_one_apply_of_unique {P : Type} {m : ℕ} (s : Fin m → P) (x : P) (j : Fin m)
    (hj : ∀ i, s i = x → i = j) : (∑ i : Fin m, Finsupp.single (s i) (1 : ℤ)) x =
      if s j = x then 1 else 0 := by
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single j]
  · rw [Finsupp.single_apply]
  · intro i _ hij
    rw [Finsupp.single_apply, if_neg]
    exact fun h => hij (hj i h)
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem sum_single_one_apply_eq_zero {P : Type} {m : ℕ} (s : Fin m → P) (x : P) (hj : ∀ i, s i ≠ x) :
    (∑ i : Fin m, Finsupp.single (s i) (1 : ℤ)) x = 0 := by
  rw [Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finsupp.single_apply, if_neg (hj i)]

theorem one_sub_mul_geom_sum_one_sub {R : Type} [CommRing R] (X : R) (n : ℕ) :
    1 - X * ∑ k ∈ Finset.range n, (1 - X) ^ k = (1 - X) ^ n := by
  have h := geom_sum_mul_neg (1 - X) n
  rw [sub_sub_cancel] at h
  linear_combination (-1 : R) * h

theorem exists_const_of_finrank_eq_one {k L : Type} [Field k] [Field L] [Algebra k L] {D : B.HDiv k L}
    (hD0 : ∀ V, 0 ≤ D V) (hr : Module.finrank k (B.LSp D) = 1) (l : L) (hl : B.InL D l) :
    ∃ μ : k, l = algebraMap k L μ := by
  have hmem : l ∈ B.LSp D := Submodule.subset_span hl
  have h1 : (1 : L) ∈ B.LSp D := Submodule.subset_span (fun V t ht => by
    rw [map_one]
    have h := valuation_unif_pos_and_lt_one V ht
    exact one_le_zpow_of_nonpos₀ h.1 h.2.le (by linarith [hD0 V]))
  have hne : (⟨1, h1⟩ : B.LSp D) ≠ 0 := by
    intro h0
    have := congrArg Subtype.val h0
    simp at this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hr ⟨l, hmem⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at this
  rw [← this, Algebra.smul_def, mul_one]

theorem valuation_eq_of_isUniformizer {k L : Type} [Field k] [Field L] [Algebra k L] (V : B.HPlace k L) {t s : L}
    (ht : B.IsUnif V t) (hs : B.IsUnif V s) : V.1.valuation t = V.1.valuation s :=
  le_antisymm (hs.2 t ht.1) (ht.2 s hs.1)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
