import Gln.AnabelianGeometry.CoveringTowers.Exponent.Adams

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Forms.Unimodular

open Iwasawa IsFree

variable {p : ℕ} [Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T] [IsFree p T]

theorem eq_one_of_adams {q : ℕ} (hq : 2 ≤ q) {u : Iwasawa p T} (hu : u - 1 ∈ augmentationIdeal p T ^ 2)
    (h : map p (powerMap ((3 * q : ℕ) : ℤ_[p])) u * u ^ 3 =
      map p (powerMap (q : ℤ_[p])) u ^ 3 * map p (powerMap ((3 : ℕ) : ℤ_[p])) u) : u = 1 := by
  obtain ⟨x, rfl⟩ : ∃ x, u = 1 + x := ⟨u - 1, by ring⟩
  rw [add_sub_cancel_left] at hu
  have key (n : ℕ) (hn : 2 ≤ n) : x ∈ augmentationIdeal p T ^ n := by
    induction n, hn using Nat.le_induction with
    | base => exact hu
    | succ n hn ih =>
      let π := Ideal.Quotient.mk (augmentationIdeal p T ^ (n + 1))
      have hπ (m : ℕ) : π (map p (powerMap (m : ℤ_[p])) x) = m ^ n * π x :=
        (Ideal.Quotient.eq.2 (Exponent.map_powerMap_sub_mem _ n ih)).trans <| by
          simp only [Algebra.smul_def, map_mul, map_pow, map_natCast, π]
      have hx : π x * π x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 <|
        Ideal.pow_le_pow_right (by omega) (pow_add (augmentationIdeal p T) n 2 ▸ Ideal.mul_mem_mul ih hu)
      have hcube (a b) : (1 + a * π x) ^ 3 * (1 + b * π x) = 1 + (3 * a + b) * π x := by
        linear_combination (3 * a * b + (3 * a ^ 2 + a ^ 3 * π x) * (1 + b * π x)) * hx
      have hc : ((3 ^ n - 3) * (q ^ n - 1) : ℤ_[p]) ≠ 0 := mul_ne_zero
        (sub_ne_zero.2 (mod_cast (lt_self_pow₀ (by norm_num : 1 < 3) hn).ne'))
        (sub_ne_zero.2 (mod_cast (Nat.one_lt_pow (by omega) hq).ne'))
      have : ((3 ^ n - 3) * (q ^ n - 1) : ℤ_[p]) • x ∈ augmentationIdeal p T ^ (n + 1) := by
        refine Ideal.Quotient.eq_zero_iff_mem.1 (?_ : π _ = 0)
        replace h := congr(π $h)
        simp only [map_mul, map_pow, map_add, map_one, hπ] at h
        simp only [Algebra.smul_def, map_mul, map_pow, map_sub, map_one, map_natCast, map_ofNat]
        push_cast at h
        linear_combination h + hcube (q ^ n) (3 ^ n) - hcube 1 ((3 * q) ^ n)
      simpa only [(isBasis p T).mem_augmentationIdeal_pow_iff, map_smul, smul_eq_zero_iff_right hc]
        using this
  rw [add_eq_left, ← map_eq_zero_iff _ (isBasis p T).powerSeriesEquiv.symm.injective]
  exact MvPowerSeries.ext fun d => ((isBasis p T).mem_augmentationIdeal_pow_iff _ _).1
    (key (d.degree + 2) (by omega)) d (by omega)

end MainClauses.AnabelianReciprocity.Tower.Forms.Unimodular
