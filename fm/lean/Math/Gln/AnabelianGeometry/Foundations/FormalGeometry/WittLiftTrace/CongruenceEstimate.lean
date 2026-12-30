import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.Statements

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfTrG2

open KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime]

theorem norm_p_le : ‖(p : PadicAlgCl p)‖ ≤ 1 := by
  have h : (p : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := (map_natCast _ p).symm
  rw [h, PadicAlgCl.norm_extends, Padic.norm_p]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)

theorem norm_ppow_le (a b : ℕ) (h : a ≤ b) : ‖(p : PadicAlgCl p) ^ b‖ ≤ ‖(p : PadicAlgCl p) ^ a‖ := by
  rw [norm_pow, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) norm_p_le h

theorem norm_finsum_le_one {α : Type} (s : Set α) (f : α → PadicAlgCl p) (hf : ∀ x ∈ s, ‖f x‖ ≤ 1) :
    ‖∑ᶠ x ∈ s, f x‖ ≤ 1 :=
  finsum_mem_induction (fun z => ‖z‖ ≤ 1) (by simp)
    (fun x y hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)) hf

theorem norm_teichmuller_le_one₃ {k : Type} [Field k] (om : TeichmullerMapData k p) (z : AlgebraicClosure k) : ‖om.om z‖ ≤ 1 := by
  by_cases hz : z = 0
  · rw [hz, om.zero, norm_zero]; exact zero_le_one
  · obtain ⟨n, hn, h⟩ := om.root z hz
    have hpn : 1 ≤ p ^ n - 1 := by
      have : 2 ≤ p ^ n := (Nat.le_self_pow (by omega) p).trans' (Fact.out : p.Prime).two_le
      omega
    have h1 : ‖om.om z‖ ^ (p ^ n - 1) = 1 := by rw [← norm_pow, h, norm_one]
    rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp h1]

theorem norm_add_le_of_norm_mul_sub_le (Q κ : ℕ) (hQ : 1 ≤ Q) (t S : PadicAlgCl p) (ht : ‖t‖ ≤ 1)
    (hQn : ‖(Q : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖)
    (h : ‖((Q - 1 : ℕ) : PadicAlgCl p) * t - S‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖) :
    ‖t + S‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖ := by
  have e : t + S = (Q : PadicAlgCl p) * t - (((Q - 1 : ℕ) : PadicAlgCl p) * t - S) := by
    rw [Nat.cast_sub hQ, Nat.cast_one]; ring
  rw [e]
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_neg]; exact h))
  rw [norm_mul]
  calc ‖(Q : PadicAlgCl p)‖ * ‖t‖ ≤ ‖(Q : PadicAlgCl p)‖ * 1 :=
        mul_le_mul_of_nonneg_left ht (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact hQn

end GeoOfTrG2
end G
end PadicSections
