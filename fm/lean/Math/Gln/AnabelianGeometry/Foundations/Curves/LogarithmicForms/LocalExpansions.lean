import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NonspecialDivisorExpansions.LocalData
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.PoleDivisibility

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_isSer_of_valuation_le_one [IsAlgClosed k] (hF : IsFunField k F) {V : HPlace k F} {t : F}
    (ht : IsUnif V t) {f : F} (hf : V.1.valuation f ≤ 1) : ∃ a : ℕ → k, IsSer V t f a := by
  obtain ⟨φ, hφ⟩ := laurentExpansion_at_places k F hF V t ht
  obtain ⟨-, hφt, hreg⟩ := hφ
  have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  refine ⟨fun n => (φ f).coeff (n : ℤ), ?_⟩
  have key : ∀ n : ℕ, ∀ j : ℤ, (φ (f - ∑ i ∈ Finset.range n,
      algebraMap k F ((φ f).coeff (i : ℤ)) * t ^ i)).coeff j =
      if j < n then 0 else (φ f).coeff j := by
    intro n
    induction n with
    | zero =>
      intro j
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero]
      split_ifs with hj
      · exact (hreg f).1 hf j hj
      · rfl
    | succ n ih =>
      intro j
      rw [Finset.sum_range_succ, ← sub_sub, map_sub, HahnSeries.coeff_sub, ih j, map_mul,
        map_pow, hφt, AlgHom.commutes, PadicSections.V.LaurentSeriesX, HahnSeries.single_pow, one_pow,
        LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
        HahnSeries.coeff_single, smul_eq_mul, nsmul_eq_mul, mul_one]
      push_cast
      by_cases h1 : j = (n : ℤ)
      · subst h1; simp
      · split_ifs <;> first | omega | simp
  intro n
  set g := f - ∑ i ∈ Finset.range n, algebraMap k F ((φ f).coeff (i : ℤ)) * t ^ i with hg
  have hv : V.1.valuation (g * t ^ (-(n : ℤ))) ≤ 1 := by
    apply (hreg _).2
    intro m hm
    have hφg : φ (g * t ^ (-(n : ℤ))) = φ g * HahnSeries.single (-(n : ℤ)) 1 := by
      rw [map_mul, map_zpow₀, hφt, PadicSections.V.LaurentSeriesX]
      congr 1
      rw [zpow_neg, zpow_natCast, HahnSeries.single_pow, one_pow]
      apply inv_eq_of_mul_eq_one_right
      rw [HahnSeries.single_mul_single, one_mul]
      simp
    rw [hφg]
    have := HahnSeries.coeff_mul_single_add (r := (1 : k)) (x := φ g) (a := m + n) (b := -(n : ℤ))
    rw [mul_one, show m + n + -(n : ℤ) = m by ring] at this
    rw [this, hg, key n]
    rw [if_pos (by omega)]
  rw [map_mul, map_zpow₀] at hv
  have hpos : 0 < V.1.valuation t ^ (n : ℤ) := by
    have : 0 < V.1.valuation t := zero_lt_iff.2 ht0
    exact zpow_pos this _
  calc V.1.valuation g = V.1.valuation g * V.1.valuation t ^ (-(n : ℤ)) * V.1.valuation t ^ (n : ℤ) := by
        rw [mul_assoc, ← zpow_add₀ ht0]; simp
    _ ≤ 1 * V.1.valuation t ^ (n : ℤ) := by gcongr
    _ = V.1.valuation t ^ n := by simp

theorem valuation_uniformizer_pow_mul_le_one {D : HDiv k F} {f : F} (hf : f ∈ LSp D) {V : HPlace k F} {t : F}
    (ht : IsUnif V t) (m : ℕ) (hm : D V ≤ m) : V.1.valuation (t ^ m * f) ≤ 1 := by
  have h1 := mem_riemannRochSpace_iff_inL₃.1 hf V t ht
  have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have h2 : V.1.valuation f ≤ V.1.valuation t ^ (-(m : ℤ)) :=
    h1.trans (valuation_uniformizer_zpow_le_of_le ht (by omega))
  rw [map_mul, map_pow]
  calc V.1.valuation t ^ m * V.1.valuation f ≤ V.1.valuation t ^ m * V.1.valuation t ^ (-(m : ℤ)) := by
        gcongr
    _ = 1 := by rw [← zpow_natCast, ← zpow_add₀ ht0]; simp

end G
end PadicSections
