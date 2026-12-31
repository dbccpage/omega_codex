import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ResidueTheoremByTrace

namespace PadicSections
namespace V

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem ne_zero_of_isUniformizer₂ {V : HPlace k F} {t : F} (ht : IsUnif V t) : t ≠ 0 := by
  intro h; exact Voc_unif_ne_zero V ht (by rw [h, map_zero])

theorem valuation_uniformizer_unique {V : HPlace k F} {t t' : F} (ht : IsUnif V t) (ht' : IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem valuation_le_one_of_mul_le {V : HPlace k F} {a b : F} (hb : V.1.valuation b ≠ 0)
    (h : V.1.valuation a * V.1.valuation b ≤ V.1.valuation b) : V.1.valuation a ≤ 1 := by
  have h2 : V.1.valuation a * V.1.valuation b * (V.1.valuation b)⁻¹ ≤
      V.1.valuation b * (V.1.valuation b)⁻¹ := by gcongr
  rwa [mul_assoc, mul_inv_cancel₀ hb, mul_one] at h2

theorem valuation_le_pow_iff_laurent_coeff_eq_zero {V : HPlace k F} {t : F} {φ : F →ₐ[k] LaurentSeries k}
    (hφ : IsLaurentExpansionAt V t φ) (f : F) (m : ℕ) :
    V.1.valuation f ≤ V.1.valuation t ^ m ↔ ∀ n : ℤ, n < m → (φ f).coeff n = 0 := by
  have ht0 : t ≠ 0 := ne_zero_of_isUniformizer₂ hφ.1
  have hX : φ (t ^ m) = HahnSeries.single (m : ℤ) (1 : k) := by
    rw [map_pow, hφ.2.1, LaurentSeriesX, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  set g := f / t ^ m with hg
  have hfg : f = g * t ^ m := by rw [hg, div_mul_cancel₀ _ (pow_ne_zero _ ht0)]
  have hcoeff : ∀ n : ℤ, (φ f).coeff (n + m) = (φ g).coeff n := by
    intro n; rw [hfg, map_mul, hX, HahnSeries.coeff_mul_single_add, mul_one]
  have hvt : V.1.valuation (t ^ m) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero _ (Voc_unif_ne_zero V hφ.1)
  constructor
  · intro h n hn
    have hv : V.1.valuation g ≤ 1 := by
      apply valuation_le_one_of_mul_le hvt
      rw [← map_mul, ← hfg, map_pow]; exact h
    have := hcoeff (n - m)
    rw [sub_add_cancel] at this
    rw [this]
    exact (hφ.2.2 g).1 hv _ (by omega)
  · intro h
    have hv : V.1.valuation g ≤ 1 := by
      refine (hφ.2.2 g).2 fun n hn => ?_
      rw [← hcoeff n]; exact h _ (by omega)
    rw [hfg, map_mul, map_pow]
    calc V.1.valuation g * V.1.valuation t ^ m ≤ 1 * V.1.valuation t ^ m :=
          by gcongr
      _ = V.1.valuation t ^ m := one_mul _

theorem place_valuation_const_eq_one₁₃ (V : HPlace k F) {c : k} (hc : c ≠ 0) :
    V.1.valuation (algebraMap k F c) = 1 := by
  have h1 : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap k F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have h3 : V.1.valuation (algebraMap k F c) * V.1.valuation (algebraMap k F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = V.1.valuation (algebraMap k F c) * V.1.valuation (algebraMap k F c⁻¹) := h3.symm
    _ ≤ V.1.valuation (algebraMap k F c) * 1 := by gcongr
    _ = _ := mul_one _

theorem valuation_aeval_le_one₄ (V : HPlace k F) {θ : F} (hθ : V.1.valuation θ ≤ 1) (p : Polynomial k) :
    V.1.valuation (Polynomial.aeval θ p) ≤ 1 := by
  rw [V.1.valuation_le_one_iff] at hθ ⊢
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact V.1.add_mem _ _ hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact V.1.mul_mem _ _ (V.2.1 a) (V.1.pow_mem hθ n)

theorem valuation_aeval_eq_one_of_eval_ne_zero₄ (V : HPlace k F) {θ : F} {c : k}
    (hθ : V.1.valuation (θ - algebraMap k F c) < 1) (q : Polynomial k) (hq : q.eval c ≠ 0) :
    V.1.valuation (Polynomial.aeval θ q) = 1 := by
  have hθ1 : V.1.valuation θ ≤ 1 := by
    have : θ = (θ - algebraMap k F c) + algebraMap k F c := by ring
    rw [this]
    refine (V.1.valuation.map_add _ _).trans (max_le hθ.le ?_)
    exact (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  set p := q - Polynomial.C (q.eval c) with hp
  have hroot : p.IsRoot c := by simp [hp]
  have hdecomp := (Polynomial.mul_divByMonic_eq_iff_isRoot).2 hroot
  have key : Polynomial.aeval θ q - algebraMap k F (q.eval c) =
      (θ - algebraMap k F c) * Polynomial.aeval θ (p /ₘ (Polynomial.X - Polynomial.C c)) := by
    have := congrArg (Polynomial.aeval θ) hdecomp
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hp] at this
    rw [← this]
  have hsmall : V.1.valuation (Polynomial.aeval θ q - algebraMap k F (q.eval c)) < 1 := by
    rw [key, map_mul]
    calc V.1.valuation (θ - algebraMap k F c) *
          V.1.valuation (Polynomial.aeval θ (p /ₘ (Polynomial.X - Polynomial.C c)))
        ≤ V.1.valuation (θ - algebraMap k F c) * 1 := by gcongr; exact valuation_aeval_le_one₄ V hθ1 _
      _ < 1 := by rw [mul_one]; exact hθ
  have hq1 := place_valuation_const_eq_one₁₃ V hq
  have : Polynomial.aeval θ q = (Polynomial.aeval θ q - algebraMap k F (q.eval c)) +
      algebraMap k F (q.eval c) := by ring
  rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [hq1]; exact hsmall), hq1]

end V
end PadicSections
