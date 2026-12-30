import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.GaloisEquivariance
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero

namespace PadicSections
namespace G
namespace MovingDivisorSupport

open B V

theorem move {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] (hK : IsFunField k K)
    (n : ℕ) (x : PicardZero k K) (hx : n • x = 0) (S : Finset (HPlace k K)) :
    ∃ D : DegreeZeroDivisors k K, (QuotientAddGroup.mk D : PicardZero k K) = x ∧
      (∀ P ∈ S, (D : HDiv k K) P = 0) ∧ ∃ f : K, f ≠ 0 ∧ IsDivOf k K f (n • (D : HDiv k K)) := by
  obtain ⟨D0, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h1 : n • D0 ∈ (Prin k K).addSubgroupOf (DegreeZeroDivisors k K) := by
    rw [← QuotientAddGroup.eq_zero_iff]; simpa using hx
  rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_nsmul] at h1
  obtain ⟨f0, hf0, hdf0⟩ := h1
  obtain ⟨h, H, hh, hH, hmove⟩ := PadicSections.K.moving_lemma_curve k K hK (D0 : HDiv k K) S
  have hHdeg : HDiv.deg H = 0 := PadicSections.K.deg_principal_eq_zero k K hK H ⟨h, hh, hH⟩
  have hmem : (D0 : HDiv k K) + H ∈ DegreeZeroDivisors k K := by
    have h2 : HDiv.deg (D0 : HDiv k K) = 0 := D0.2
    change degHom k K ((D0 : HDiv k K) + H) = 0
    rw [map_add]; change HDiv.deg (D0 : HDiv k K) + HDiv.deg H = 0
    rw [h2, hHdeg, add_zero]
  refine ⟨⟨_, hmem⟩, ?_, hmove, f0 * h ^ n, mul_ne_zero hf0 (pow_ne_zero _ hh), ?_⟩
  · rw [QuotientAddGroup.eq]
    rw [AddSubgroup.mem_addSubgroupOf]
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    have : -((D0 : HDiv k K) + H) + (D0 : HDiv k K) = -H := by abel
    rw [this]; exact (Prin k K).neg_mem ⟨h, hh, hH⟩
  · have := isDivOf_mul_add₄ hdf0 (isDivOf_pow_nsmul₁₂ hH n)
    simpa [smul_add] using this

end MovingDivisorSupport
end G
end PadicSections
