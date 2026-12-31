import Mathlib

namespace PadicSections
namespace G

variable {F : Type} [Field F]

theorem newton_exists_approx_root (V : ValuationSubring F) (t : F)
    (ht : ∀ a : F, V.valuation a < 1 → V.valuation a ≤ V.valuation t) (ht1 : V.valuation t < 1)
    (l : ℕ) (hl : V.valuation (l : F) = 1) (u : F) (hu : V.valuation (u - 1) < 1) (N : ℕ) :
    ∃ z : F, V.valuation (z - 1) < 1 ∧ V.valuation (z ^ l - u) ≤ V.valuation t ^ (N + 1) := by
  have hl0 : (l : F) ≠ 0 := by
    intro h; rw [h, map_zero] at hl; exact zero_ne_one hl
  have hvt0 : 0 ≤ V.valuation t := zero_le
  induction N with
  | zero =>
    refine ⟨1, by simp, ?_⟩
    rw [one_pow, zero_add, pow_one]
    apply ht
    rw [Valuation.map_sub_swap]; exact hu
  | succ N ih =>
    obtain ⟨z, hz1, hz⟩ := ih
    have hvz : V.valuation z = 1 := by
      have := Valuation.map_eq_of_sub_lt V.valuation (x := 1) (y := z) (by simpa using hz1)
      simpa using this
    have hz0 : z ≠ 0 := by
      intro h; rw [h, map_zero] at hvz; exact zero_ne_one hvz
    set r := z ^ l - u with hr
    set δ := -r / ((l : F) * z ^ (l - 1)) with hδ
    have hden : V.valuation ((l : F) * z ^ (l - 1)) = 1 := by
      rw [map_mul, map_pow, hl, hvz, one_pow, one_mul]
    have hvδ : V.valuation δ = V.valuation r := by
      rw [hδ, map_div₀, Valuation.map_neg, hden, div_one]
    have hδle : V.valuation δ ≤ V.valuation t ^ (N + 1) := hvδ ▸ hz
    have hδlt : V.valuation δ < 1 :=
      lt_of_le_of_lt hδle (pow_lt_one₀ hvt0 ht1 (Nat.succ_ne_zero N))
    have hzV : z ∈ V := (V.valuation_le_one_iff z).1 hvz.le
    have hδV : δ ∈ V := (V.valuation_le_one_iff δ).1 hδlt.le
    obtain ⟨K, hK⟩ := Polynomial.binomExpansion (Polynomial.X ^ l : Polynomial V) ⟨z, hzV⟩ ⟨δ, hδV⟩
    have hK' : (z + δ) ^ l = z ^ l + (l : F) * z ^ (l - 1) * δ + (K : F) * δ ^ 2 := by
      have := congrArg (fun x : V => (x : F)) hK
      simpa [Polynomial.derivative_X_pow] using this
    refine ⟨z + δ, ?_, ?_⟩
    · rw [add_sub_right_comm]
      exact Valuation.map_add_lt _ hz1 hδlt
    · have hmul : (l : F) * z ^ (l - 1) * δ = -r := by
        have : (l : F) * z ^ (l - 1) ≠ 0 := mul_ne_zero hl0 (pow_ne_zero _ hz0)
        rw [hδ]; field_simp
      have hkey : (z + δ) ^ l - u = (K : F) * δ ^ 2 := by
        rw [hK', hmul, hr]; ring
      rw [hkey, map_mul, map_pow]
      have hKle : V.valuation (K : F) ≤ 1 := (V.valuation_le_one_iff _).2 K.2
      calc V.valuation (K : F) * V.valuation δ ^ 2 ≤ 1 * (V.valuation t ^ (N + 1)) ^ 2 := by
            gcongr
        _ ≤ V.valuation t ^ (N + 1 + 1) := by
          rw [one_mul, ← pow_mul]
          exact pow_le_pow_right_of_le_one' ht1.le (by omega)

end G
end PadicSections
