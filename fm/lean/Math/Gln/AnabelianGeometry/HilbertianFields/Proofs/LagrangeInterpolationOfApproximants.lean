import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
import Gln.AnabelianGeometry.HilbertianFields.Proofs.LagrangeInterpolationSubmodule
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open scoped Classical

theorem lagrange_interpolation_of_approximants : HilbertianFields.LagrangeInterpolationOfApproximants := by
  intro K Ω J _ _ _ C ξ W Y D hC hD hW hz
  obtain ⟨S, hS, cS⟩ := hC.exists_subset_card_eq (D + 1)
  refine ⟨Lagrange.interpolate S (algebraMap K Ω) ξ, fun c hc => (sub_eq_zero.1 (hz _ ?_ fun j => ?_)).symm⟩
  · rw [LagrangeInterpolation₂.eval_lagrange_interpolate_algebraMap]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨c, hc, rfl⟩)
      (Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hS hs, rfl⟩))
  · exact LagrangeInterpolation₂.sub_lagrange_interpolate_mem S ξ (W j) (Y j) (by rw [cS]; exact Nat.lt_succ_of_le (hD j)) c (hW j c hc) fun s hs => hW j s (hS hs)
end HilbertianFields.HilbertianProofs
