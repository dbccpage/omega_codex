import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PBasisTranslation

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem pi_pow (t : F) (c : k) {p i : ℕ} (hi : i < p) :
    (t - algebraMap k F c) ^ i =
      ∑ s : Fin p, algebraMap k F ((i.choose s : k) * (-c) ^ (i - s)) * t ^ (s : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun s => algebraMap k F ((i.choose s : k) * (-c) ^ (i - s)) *
    t ^ s) p]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (Nat.succ_le_of_lt hi))]
  · rw [sub_eq_add_neg, add_pow, ← map_neg]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [map_mul, map_pow, map_natCast]
    ring
  · intro m _ hm
    have : i < m := by simp at hm; omega
    rw [Nat.choose_eq_zero_of_lt this]
    simp

theorem coord_change (p : ℕ) [Fact p.Prime] [CharP F p] (t : F) (c : k) (w : Fin p → F)
    (e : Fin p → Fin p → k)
    (he : ∀ i s : Fin p, e i s ^ p = ((i : ℕ).choose s : k) * (-c) ^ ((i : ℕ) - s)) :
    ∑ i : Fin p, w i ^ p * (t - algebraMap k F c) ^ (i : ℕ) =
      ∑ s : Fin p, (∑ i : Fin p, algebraMap k F (e i s) * w i) ^ p * t ^ (s : ℕ) := by
  simp_rw [sum_pow_char, mul_pow, ← map_pow, he, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pi_pow t c i.2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

end PBasisTranslation
end G
end PadicSections

end
