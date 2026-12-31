import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

theorem inv_mem_of_isClosed_of_norm_one_sub_lt_one {F : Type} [NormedField F] (R : Subring F) (hR : IsClosed (R : Set F))
    (y : F) (hy : y ∈ R) (h1 : ‖1 - y‖ < 1) : y⁻¹ ∈ R := by
  have hy0 : y ≠ 0 := by
    rintro rfl; simp at h1
  set t := 1 - y with ht
  have hs : ∀ n, (∑ i ∈ Finset.range n, t ^ i) ∈ R := fun n =>
    Subring.sum_mem _ fun i _ => Subring.pow_mem _ (Subring.sub_mem _ (Subring.one_mem _) hy) _
  have hyt : y = 1 - t := by rw [ht]; ring
  have heq : ∀ n, (∑ i ∈ Finset.range n, t ^ i) = (1 - t ^ n) * y⁻¹ := fun n => by
    rw [← geom_sum_mul_neg, ← hyt, mul_assoc, mul_inv_cancel₀ hy0, mul_one]
  have hlim : Filter.Tendsto (fun n => (∑ i ∈ Finset.range n, t ^ i)) Filter.atTop (nhds y⁻¹) := by
    simp_rw [heq]
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1)
    have h2 := ((tendsto_const_nhds (x := (1 : F))).sub this).mul_const y⁻¹
    simpa using h2
  exact hR.mem_of_tendsto hlim (Filter.Eventually.of_forall hs)

end Hzk
end G
end PadicSections
