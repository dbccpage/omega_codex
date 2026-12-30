import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ResidueTheoremByTrace

namespace PadicSections
namespace V

open B

section Reg

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem laurent_residue_eq_zero_of_regular (a b : LaurentSeries k) (ha : ∀ n : ℤ, n < 0 → a.coeff n = 0)
    (hb : ∀ n : ℤ, n < 0 → b.coeff n = 0) : LaurentResidueMulDeriv a b = 0 := by
  unfold LaurentResidueMulDeriv
  have : ∀ n : ℤ, (n : k) * b.coeff n * a.coeff (-n) = 0 := by
    intro n
    rcases lt_trichotomy n 0 with h | h | h
    · rw [hb n h]; simp
    · subst h; simp
    · rw [ha (-n) (by omega)]; simp
  simp [this]

theorem residue_eq_zero_of_regular₂ (V : HPlace k F) (r : KaehlerDifferential k F →ₗ[k] k) (hr : IsResidueMapAt V r)
    (f h : F) (hf : V.1.valuation f ≤ 1) (hh : V.1.valuation h ≤ 1) :
    r (f • KaehlerDifferential.D k F h) = 0 := by
  obtain ⟨t, φ, hφ, hr⟩ := hr
  rw [hr]
  exact laurent_residue_eq_zero_of_regular _ _ ((hφ.2.2 f).1 hf) ((hφ.2.2 h).1 hh)

theorem differential_regular_of_regular (hE : LaurentExpansionExists) (hD : ExpansionOfDerivative) [IsAlgClosed k] (hF : IsFunField k F)
    (V : HPlace k F) (t : F) (ht : IsUnif V t) (f : F) (hf : V.1.valuation f ≤ 1) :
    ∃ u : F, O.dd (k := k) f = u • O.dd (k := k) t ∧ V.1.valuation u ≤ 1 := by
  obtain ⟨φ, hφ⟩ := hE k F hF V t ht
  obtain ⟨u, hu, hc⟩ := hD k F hF V t φ hφ f
  refine ⟨u, hu, (hφ.2.2 u).2 fun n hn => ?_⟩
  rw [hc n]
  rcases eq_or_lt_of_le (show n + 1 ≤ 0 by omega) with h | h
  · rw [h]; simp
  · rw [((hφ.2.2 f).1 hf) (n + 1) h, mul_zero]

theorem exists_smul_differential_of_high_order_zero (hE : LaurentExpansionExists) (hD : ExpansionOfDerivative) [IsAlgClosed k] (hF : IsFunField k F)
    (V : HPlace k F) (t : F) (ht : IsUnif V t) (x g y : F) (G N : ℕ)
    (hg : V.1.valuation (t ^ G * g) ≤ 1) (hy : V.1.valuation (t ^ N * y) ≤ 1)
    (hx : V.1.valuation x ≤ V.1.valuation t ^ (G + N + 1)) :
    ∃ u : F, x • (g • O.dd (k := k) y) = u • O.dd (k := k) t ∧ V.1.valuation u ≤ 1 := by
  have t0 : t ≠ 0 := fun h => Voc_unif_ne_zero V ht (by rw [h, map_zero])
  obtain ⟨us, hus, hvus⟩ := differential_regular_of_regular hE hD hF V t ht (t ^ N * y) hy
  set w' := us - (N : F) * y * t ^ (N - 1) with hw'
  have L : O.dd (k := k) (t ^ N * y) =
      t ^ N • O.dd (k := k) y + y • (((N : F) * t ^ (N - 1)) • O.dd (k := k) t) := by
    simp only [O.dd, Derivation.leibniz, Derivation.leibniz_pow]
    rw [mul_smul, Nat.cast_smul_eq_nsmul]
  have hdy : t ^ N • O.dd (k := k) y = w' • O.dd (k := k) t := by
    rw [hw']
    linear_combination (norm := module) hus - L
  refine ⟨x * (t ^ (G + N + 1))⁻¹ * (t ^ G * g) * (t * w'), ?_, ?_⟩
  · have hsc : x * (t ^ (G + N + 1))⁻¹ * (t ^ G * g) * t * t ^ N = x * g := by
      field_simp
      ring
    calc x • (g • O.dd (k := k) y) = (x * g) • O.dd (k := k) y := by rw [mul_smul]
      _ = (x * (t ^ (G + N + 1))⁻¹ * (t ^ G * g) * t) • (t ^ N • O.dd (k := k) y) := by
          rw [← mul_smul, hsc]
      _ = _ := by rw [hdy, ← mul_smul, mul_assoc _ t w']
  · have htw : t * w' = t * us - (N : F) * (t ^ N * y) := by
      rw [hw']
      rcases N with _ | n
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]
        ring
    have h1 : V.1.valuation (x * (t ^ (G + N + 1))⁻¹) ≤ 1 := by
      rw [map_mul, map_inv₀, map_pow]
      exact mul_inv_le_one_of_le₀ hx zero_le
    have h2 : V.1.valuation (t * w') ≤ 1 := by
      rw [htw]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul]; exact mul_le_one' ht.1.le hvus
      · rw [map_mul]
        have hN : V.1.valuation (N : F) ≤ 1 := (V.1.valuation_le_one_iff _).2 (natCast_mem V.1 N)
        exact mul_le_one' hN hy
    rw [map_mul, map_mul]
    exact mul_le_one' (mul_le_one' h1 hg) h2

end Reg

end V
end PadicSections
