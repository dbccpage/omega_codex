import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.ArtinRingStatements
import Gln.AnabelianGeometry.Foundations.Curves.NonspecialDivisorExpansions.KernelOfDifferential
import Gln.AnabelianGeometry.Foundations.Curves.NonspecialDivisorExpansions.ConstantSections
import Gln.AnabelianGeometry.Foundations.Curves.NonspecialDivisorExpansions.TensorIndependence

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O TensorProduct

theorem nilpotentMemCoeffIdeal_holds : NilpotentMemCoeffIdeal := by
  intro k F _ _ _ _ p _ _ hp2 g hF hg hg1 B hB t htd b c gb a hD ω hω S _ _ σ cc hid r
  classical
  have hli : LinearIndependent k (fun r => dd (k := k) (gb r)) := by
    rw [Fintype.linearIndependent_iff]
    intro μ hμ
    have hd : dd (k := k) (∑ r, μ r • gb r) = 0 := by
      simpa only [dd, map_sum, Derivation.map_smul] using hμ
    obtain ⟨u, hu⟩ := kaehlerPow_ker p hF htd hd
    have hmem : u ^ p ∈ LSp ((p : ℤ) • B) := hu ▸
      Submodule.sum_mem _ (fun r _ => Submodule.smul_mem _ _ (hD.2.2.2.1 r))
    obtain ⟨c0, hc0⟩ := eq_const_of_isReducedNonspecial hB
      (mem_riemannRochSpace_of_pow_mem p (Fact.out : p.Prime).ne_zero hmem)
    have := hD.2.2.2.2.2.1 μ (c0 ^ p) (by rw [hu, hc0, map_pow])
    intro r; exact congrFun this r
  set J := Ideal.span (Set.range cc)
  let q : S →ₗ[k] S ⧸ J := (Ideal.Quotient.mkₐ k J).toLinearMap
  have hq : ∀ x, q x = Ideal.Quotient.mk J x := fun _ => rfl
  have hc0 : ∀ i, Ideal.Quotient.mk J (cc i) = 0 := fun i => by
    rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span ⟨i, rfl⟩
  unfold HLogId at hid
  have h2 := congrArg (LinearMap.rTensor (KaehlerDifferential k F) q) hid
  simp only [map_neg, map_sum, map_sub, LinearMap.rTensor_tmul, hq, map_mul, hc0, mul_zero,
    zero_tmul, Finset.sum_const_zero, sub_zero, neg_eq_zero] at h2
  have := eq_zero_of_sum_tmul_eq_zero _ hli _ h2 r
  exact Ideal.Quotient.eq_zero_iff_mem.1 this

end G
end PadicSections
