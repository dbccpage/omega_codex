import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.CommonExponent
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.UltrametricEstimates
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.UnitPower

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem norm_powerSum_sub_card_le {l : ℕ} [Fact l.Prime] (B : Multiset (PadicAlgCl l)) (k : ℕ) (δ : ℝ)
    (hδ : 0 ≤ δ) (h : ∀ b ∈ B, ‖b ^ k - 1‖ ≤ δ) : ‖ps B k - (B.card : PadicAlgCl l)‖ ≤ δ := by
  have e : ps B k - (B.card : PadicAlgCl l) = (B.map fun b => b ^ k - 1).sum := by
    rw [Multiset.sum_map_sub, ps]; simp
  rw [e]
  exact norm_multiset_sum_le_of_forall_le _ δ hδ fun z hz => by
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hz; exact h b hb

theorem padicAlgCl_norm_add_five_le {l : ℕ} [Fact l.Prime] (a b c d e : PadicAlgCl l) (δ : ℝ) (hδ : 0 ≤ δ)
    (ha : ‖a‖ ≤ δ) (hb : ‖b‖ ≤ δ) (hc : ‖c‖ ≤ δ) (hd : ‖d‖ ≤ δ) (he : ‖e‖ ≤ δ) :
    ‖a + b + c + d + e‖ ≤ δ := by
  have := norm_multiset_sum_le_of_forall_le ({a, b, c, d, e} : Multiset (PadicAlgCl l)) δ hδ (by
    intro z hz; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption)
  simpa [add_assoc] using this

theorem padicAlgCl_norm_natCast_mul_le {l : ℕ} [Fact l.Prime] (n : ℕ) (x : PadicAlgCl l) (δ : ℝ) (h : ‖x‖ ≤ δ) :
    ‖(n : PadicAlgCl l) * x‖ ≤ δ := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans h

theorem mul_card_sub_eq_of_powerSum_limit (l : ℕ) [Fact l.Prime] (n r : ℕ) (hr : 0 < r)
    (Bp Bm Bp' Bm' : Multiset (PadicAlgCl l)) (hU : ∀ b ∈ Bp + Bm + Bp' + Bm', ‖b‖ = 1)
    (T V : ℕ → PadicAlgCl l)
    (h1 : ∀ m : ℕ, 1 ≤ m → r ∣ m → T m = (r : PadicAlgCl l) * (ps Bm' (m / r) - ps Bp' (m / r)))
    (h2 : ∀ m : ℕ, 1 ≤ m → T m = (n : PadicAlgCl l) * (ps Bm m - ps Bp m) + V m)
    (hV : ∀ δ : ℝ, 0 < δ → ∃ J : ℕ, ∀ m : ℕ, 1 ≤ m → l ^ J ∣ m → ‖V m‖ ≤ δ) :
    (r : ℤ) * ((Bp'.card : ℤ) - Bm'.card) = (n : ℤ) * ((Bp.card : ℤ) - Bm.card) := by
  set D : PadicAlgCl l := (n : PadicAlgCl l) * ((Bm.card : PadicAlgCl l) - Bp.card) -
    (r : PadicAlgCl l) * ((Bm'.card : PadicAlgCl l) - Bp'.card) with hDdef
  have hD : ∀ δ : ℝ, 0 < δ → ‖D‖ ≤ δ := by
    intro δ hδ
    obtain ⟨N0, hN0p, hN0⟩ := exists_gt_forall_norm_pow_sub_one_le unitHasPowerNearOne_holds l (Bp + Bm + Bp' + Bm') hU δ hδ 0
    obtain ⟨J, hJ⟩ := hV δ hδ
    have hpow : ∀ b ∈ Bp + Bm + Bp' + Bm', ∀ t : ℕ, ‖b ^ (N0 * t) - 1‖ ≤ δ := by
      intro b hb t
      rw [pow_mul]
      exact (ultrametric_norm_pow_sub_one_le _ (by rw [norm_pow, hU b hb, one_pow]) t).trans (hN0 b hb)
    have hl0 : 0 < l ^ J := pow_pos (Fact.out : l.Prime).pos J
    set m := r * N0 * l ^ J with hm
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hmr : m / r = N0 * l ^ J := by rw [hm, mul_assoc, Nat.mul_div_cancel_left _ hr]
    have hmN : m = N0 * (r * l ^ J) := by rw [hm]; ring
    have eBm := norm_powerSum_sub_card_le Bm m δ hδ.le fun b hb => hmN ▸ hpow b (by simp [hb]) _
    have eBp := norm_powerSum_sub_card_le Bp m δ hδ.le fun b hb => hmN ▸ hpow b (by simp [hb]) _
    have eBm' := norm_powerSum_sub_card_le Bm' (m / r) δ hδ.le fun b hb => hmr ▸ hpow b (by simp [hb]) _
    have eBp' := norm_powerSum_sub_card_le Bp' (m / r) δ hδ.le fun b hb => hmr ▸ hpow b (by simp [hb]) _
    have hT1 := h1 m hm1 ⟨N0 * l ^ J, by rw [hm]; ring⟩
    have hT2 := h2 m hm1
    have hVm := hJ m hm1 ⟨r * N0, by rw [hm]; ring⟩
    have e : D = (n : PadicAlgCl l) * -(ps Bm m - Bm.card) + (n : PadicAlgCl l) * (ps Bp m - Bp.card) +
        -V m + (r : PadicAlgCl l) * (ps Bm' (m / r) - Bm'.card) +
        (r : PadicAlgCl l) * -(ps Bp' (m / r) - Bp'.card) := by
      rw [hDdef]; linear_combination hT1 - hT2
    rw [e]
    refine padicAlgCl_norm_add_five_le _ _ _ _ _ δ hδ.le (padicAlgCl_norm_natCast_mul_le _ _ _ (by rwa [norm_neg]))
      (padicAlgCl_norm_natCast_mul_le _ _ _ eBp) (by rwa [norm_neg]) (padicAlgCl_norm_natCast_mul_le _ _ _ eBm')
      (padicAlgCl_norm_natCast_mul_le _ _ _ (by rwa [norm_neg]))
  have hD0 : D = 0 := by
    by_contra hne
    have hpos : 0 < ‖D‖ := norm_pos_iff.mpr hne
    have := hD (‖D‖ / 2) (by positivity)
    linarith
  apply Int.cast_injective (α := PadicAlgCl l)
  push_cast
  rw [hDdef] at hD0
  linear_combination hD0

end FunctionFieldLFunctionRoots
end G
end PadicSections
