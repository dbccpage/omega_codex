import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Derivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Values
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.DiscretePlaces

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section FunField

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem dx_inv_eq_neg_inv_sq_mul {t : F} (ht : t ≠ 0) : dx k F t⁻¹ = -(t⁻¹ ^ 2 * dx k F t) := by
  have h := (dx k F).leibniz t t⁻¹
  rw [mul_inv_cancel₀ ht, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  have hinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
  linear_combination (-t⁻¹) * h - (dx k F t⁻¹) * hinv

theorem dx_inv_pow_succ {t : F} (ht : t ≠ 0) (M : ℕ) :
    dx k F (t⁻¹ ^ (M + 1)) = -((M : F) + 1) * t⁻¹ ^ (M + 2) * dx k F t := by
  rw [Derivation.leibniz_pow, dx_inv_eq_neg_inv_sq_mul ht]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

theorem uniq_laurent [IsAlgClosed k] (V : Place k F) {t : F} (ht : IsUnif V t)
    (hdt : dx k F t ≠ 0) (N : ℕ) :
    ∀ g : F, t ^ N * g ∈ V.1 → ∃ a : k, ∃ H : F,
      g - algebraMap k F a * t⁻¹ - dx k F H / dx k F t ∈ V.1 := by
  induction N with
  | zero =>
    intro g hg
    refine ⟨0, 0, ?_⟩
    simpa using hg
  | succ N ih =>
    intro g hg
    obtain ⟨c, hc⟩ := exists_value_thm V hg
    have ht0 : t ≠ 0 := ht.1
    have hle := ht.2.2 _ hc
    have hmem : (t ^ (N + 1) * g - algebraMap k F c) * t⁻¹ ∈ V.1 := by
      rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
      have hvt : V.1.valuation t ≠ 0 := by simpa using ht0
      calc V.1.valuation (t ^ (N + 1) * g - algebraMap k F c) * (V.1.valuation t)⁻¹
          ≤ V.1.valuation t * (V.1.valuation t)⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hvt
    set g' := g - algebraMap k F c * t⁻¹ ^ (N + 1) with hg'
    have hg'mem : t ^ N * g' ∈ V.1 := by
      have e : t ^ N * g' = (t ^ (N + 1) * g - algebraMap k F c) * t⁻¹ := by
        have h1 : t ^ N * t⁻¹ ^ (N + 1) = t⁻¹ := by
          rw [inv_pow, pow_succ]; field_simp
        have h2 : t ^ (N + 1) * t⁻¹ = t ^ N := by
          rw [pow_succ]; field_simp
        rw [hg']
        linear_combination (-(algebraMap k F c)) * h1 - g * h2
      rw [e]; exact hmem
    obtain ⟨a, H, hH⟩ := ih g' hg'mem
    rcases N with _ | M
    · refine ⟨a + c, H, ?_⟩
      have e : g - algebraMap k F (a + c) * t⁻¹ - dx k F H / dx k F t =
          g' - algebraMap k F a * t⁻¹ - dx k F H / dx k F t := by
        rw [hg', map_add]
        ring
      rw [e]; exact hH
    · set H0 := algebraMap k F (-c / ((M : k) + 1)) * t⁻¹ ^ (M + 1) with hH0
      have hM : ((M : k) + 1) ≠ 0 := Nat.cast_add_one_ne_zero M
      have hdH0 : dx k F H0 = algebraMap k F c * t⁻¹ ^ (M + 2) * dx k F t := by
        rw [hH0, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul,
          dx_inv_pow_succ ht0 M, map_div₀, map_neg]
        have e1 : ((M : F) + 1) = algebraMap k F ((M : k) + 1) := by simp
        have hM' : algebraMap k F ((M : k) + 1) ≠ 0 := (_root_.map_ne_zero _).2 hM
        rw [e1]
        field_simp
      refine ⟨a, H + H0, ?_⟩
      have e : g - algebraMap k F a * t⁻¹ - dx k F (H + H0) / dx k F t =
          g' - algebraMap k F a * t⁻¹ - dx k F H / dx k F t := by
        rw [map_add, add_div, hdH0, mul_div_cancel_right₀ _ hdt, hg']
        ring
      rw [e]; exact hH

theorem uniq_decomp [IsAlgClosed k] (V : Place k F) {t : F} (ht : IsUnif V t) (f : F) :
    ∃ a : k, ∃ H r : F, IsRegularAt V r ∧
      f = a • (dx k F t / t) + dx k F H + r := by
  have hdt := dx_ne_zero_of_uniformiser V ht
  set g := f / dx k F t with hg
  have hN : ∃ N : ℕ, t ^ N * g ∈ V.1 := by
    by_cases hg0 : g = 0
    · exact ⟨0, by rw [hg0, mul_zero]; exact V.1.zero_mem⟩
    · obtain ⟨n, hn⟩ := cutex_arch V t g⁻¹ ht.2.1 (inv_ne_zero hg0)
      refine ⟨n, ?_⟩
      rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_pow]
      have hg1 : V.1.valuation g⁻¹ * V.1.valuation g = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hg0, map_one]
      calc V.1.valuation t ^ n * V.1.valuation g ≤ V.1.valuation g⁻¹ * V.1.valuation g :=
            by gcongr
        _ = 1 := hg1
  obtain ⟨N, hN⟩ := hN
  obtain ⟨a, H, hH⟩ := uniq_laurent V ht hdt N g hN
  refine ⟨a, H, (g - algebraMap k F a * t⁻¹ - dx k F H / dx k F t) * dx k F t,
    ⟨t, ht, hdt, by rw [mul_div_cancel_right₀ _ hdt]; exact hH⟩, ?_⟩
  rw [hg, Algebra.smul_def]
  field_simp
  ring

theorem uniq_eq_of_hyps [IsAlgClosed k] (V : Place k F) (φ ψ : F →ₗ[k] k)
    (h1 : ∀ f : F, IsRegularAt V f → φ f = 0) (h2 : ∀ g : F, φ (dx k F g) = 0)
    (g1 : ∀ f : F, IsRegularAt V f → ψ f = 0) (g2 : ∀ g : F, ψ (dx k F g) = 0) {t : F}
    (ht : IsUnif V t) (h3 : φ (dx k F t / t) = 1) (g3 : ψ (dx k F t / t) = 1) (f : F) :
    φ f = ψ f := by
  obtain ⟨a, H, r, hr, rfl⟩ := uniq_decomp V ht f
  simp only [map_add, map_smul, h1 r hr, h2 H, g1 r hr, g2 H, h3, g3]

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
