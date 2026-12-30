import Gln.AnabelianGeometry.Foundations.Adeles.LevelNorm.IntegralBasis

namespace PadicSections
namespace G

open Classical

theorem finrank_range_mulLeft_pi_eq_sum {k ι : Type} [Field k] [Fintype ι] (R : ι → Type)
    [∀ i, Field (R i)] [∀ i, Algebra k (R i)] [∀ i, Module.Finite k (R i)] (w : ∀ i, R i) :
    Module.finrank k (LinearMap.range (LinearMap.mulLeft k w)) =
      ∑ i ∈ Finset.univ.filter (fun i => w i ≠ 0), Module.finrank k (R i) := by
  have hmem : ∀ (y : LinearMap.range (LinearMap.mulLeft k w)) (i : ι),
      (y : ∀ i, R i) i ∈ LinearMap.range (LinearMap.mulLeft k (w i)) := by
    rintro ⟨y, z, rfl⟩ i
    exact ⟨z i, rfl⟩
  let g : LinearMap.range (LinearMap.mulLeft k w) →ₗ[k]
      ∀ i, LinearMap.range (LinearMap.mulLeft k (w i)) :=
    LinearMap.pi fun i =>
      (((LinearMap.proj i : (∀ i, R i) →ₗ[k] R i).comp
        (LinearMap.range (LinearMap.mulLeft k w)).subtype).codRestrict _ fun y => hmem y i)
  have hg : Function.Bijective g := by
    constructor
    · intro y y' h
      apply Subtype.ext
      funext i
      have := congrArg (fun u => ((u i : R i))) h
      exact this
    · intro u
      choose z hz using fun i => (u i).2
      refine ⟨⟨LinearMap.mulLeft k w z, z, rfl⟩, ?_⟩
      funext i
      apply Subtype.ext
      exact hz i
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective g hg), Module.finrank_pi_fintype,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : w i = 0
  · rw [if_neg (not_not.mpr h)]
    have : LinearMap.range (LinearMap.mulLeft k (w i)) = ⊥ := by
      rw [h, LinearMap.mulLeft_zero_eq_zero, LinearMap.range_zero]
    rw [this, finrank_bot]
  · rw [if_pos h]
    have : LinearMap.range (LinearMap.mulLeft k (w i)) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro y
      exact ⟨(w i)⁻¹ * y, by simp [LinearMap.mulLeft_apply, ← mul_assoc, mul_inv_cancel₀ h]⟩
    rw [this, finrank_top]

end G
end PadicSections
