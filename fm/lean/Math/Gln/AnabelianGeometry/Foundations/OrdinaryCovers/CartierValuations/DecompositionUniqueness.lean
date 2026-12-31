import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Implications

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem infiniteOrderEqZeroImplication_holds (q : ℕ) : InfiniteOrderEqZeroImplication.{u} q := by
  intro hD k F _ _ _ _ _ hq hF V t ht h hh
  by_contra h0
  obtain ⟨a, ha⟩ := hD k F hq hF V t ht h h0
  have htne : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have hpos : 0 < V.1.valuation t := zero_lt_iff.2 htne
  have h1 := hh (a + 1).toNat
  rw [ha, ← zpow_natCast] at h1
  have h2 : V.1.valuation t ^ (((a + 1).toNat : ℕ) : ℤ) ≤ V.1.valuation t ^ (a + 1) :=
    zpow_le_zpow_right_of_le_one₀ hpos ht.1.le (Int.self_le_toNat _)
  have h3 : V.1.valuation t ^ (a + 1) < V.1.valuation t ^ a :=
    zpow_lt_zpow_right_of_lt_one₀ hpos ht.1 (lt_add_one a)
  exact absurd (h1.trans h2) (not_le.2 h3)

theorem formEqZeroOfCoeffsImplication_holds (q : ℕ) : FormEqZeroOfCoeffsImplication.{u} q := by
  intro hZ k F _ _ _ _ _ hq hF V t ht ω a hω ha0
  obtain ⟨h, hω, hs⟩ := hω
  have h0 : h = 0 := hZ k F hq hF V t ht h (fun n => by simpa [ha0] using hs n)
  rw [hω, h0, zero_smul]

theorem frobeniusCoeffUniqueImplication_holds (q : ℕ) : FrobeniusCoeffUniqueImplication.{u} q := by
  intro hMin hZ k F _ _ _ _ _ hq hF V t ht g g' hgg
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : CharP F q := charP_of_injective_algebraMap (algebraMap k F).injective q
  have hsum : ∑ j : Fin q, (g j - g' j) ^ q * t ^ (j : ℕ) = 0 := by
    simp_rw [sub_pow_char, sub_mul]
    rw [Finset.sum_sub_distrib, hgg, sub_self]
  have htne : t ≠ 0 := fun h0 => Voc_unif_ne_zero V ht (by rw [h0, map_zero])
  funext j
  have hterm : (g j - g' j) ^ q * t ^ (j : ℕ) = 0 := by
    apply hZ k F hq hF V t ht
    intro n
    have hm := hMin k F hq hF V t ht (fun i => g i - g' i) (n : ℤ)
      (by beta_reduce; rw [hsum, map_zero]; exact zero_le')
    simpa [zpow_natCast] using hm j
  rcases mul_eq_zero.1 hterm with h1 | h1
  · exact sub_eq_zero.1 ((pow_eq_zero_iff hq.ne_zero).1 h1)
  · exact absurd h1 (pow_ne_zero _ htne)

end Z
end PadicSections
