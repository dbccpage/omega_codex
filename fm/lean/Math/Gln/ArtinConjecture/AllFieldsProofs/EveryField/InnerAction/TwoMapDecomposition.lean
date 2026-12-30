import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ComplexesToMatrices

theorem exists_generalizedInverse {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) :
    ∃ ν : W →ₗ[K] V, ∀ v, f (ν (f v)) = f v := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict (LinearMap.range_rangeRestrict f)
  obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range f).subtype (Submodule.ker_subtype _)
  refine ⟨s ∘ₗ q, fun v => ?_⟩
  have e1 : q (f v) = f.rangeRestrict v := by
    have := LinearMap.congr_fun hq (f.rangeRestrict v)
    simpa using this
  have e2 : f.rangeRestrict (s (q (f v))) = q (f v) := LinearMap.congr_fun hs (q (f v))
  have e3 : f (s (q (f v))) = ((f.rangeRestrict (s (q (f v))) : LinearMap.range f) : W) := rfl
  simp only [LinearMap.comp_apply]
  rw [e3, e2, e1]
  rfl

theorem decomp2 {K V W1 W2 : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W1] [Module K W1]
    [AddCommGroup W2] [Module K W2] (r : V →ₗ[K] W1) (d : V →ₗ[K] W2) :
    ∃ (p : V →ₗ[K] V) (α : W1 →ₗ[K] V) (β : W2 →ₗ[K] V), r ∘ₗ p = 0 ∧ d ∘ₗ p = 0 ∧
      LinearMap.id = p + α ∘ₗ r + β ∘ₗ d := by
  obtain ⟨ν1, h1⟩ := exists_generalizedInverse r
  let p1 : V →ₗ[K] V := LinearMap.id - ν1 ∘ₗ r
  have hp1 : ∀ v, r (p1 v) = 0 := fun v => by simp [p1, h1]
  let q : V →ₗ[K] W2 := d ∘ₗ p1
  obtain ⟨ν2, h2⟩ := exists_generalizedInverse q
  refine ⟨p1 ∘ₗ (LinearMap.id - ν2 ∘ₗ q), ν1 - p1 ∘ₗ ν2 ∘ₗ d ∘ₗ ν1, p1 ∘ₗ ν2, ?_, ?_, ?_⟩
  · ext v; simp only [LinearMap.comp_apply, LinearMap.zero_apply]; exact hp1 _
  · ext v
    have e : d (p1 (ν2 (q v))) = q v := h2 v
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply, map_sub]
    change q v - q (ν2 (q v)) = 0
    rw [show q (ν2 (q v)) = q v from e, sub_self]
  · ext v
    simp only [p1, q, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply, map_sub]
    abel

end ArtinAllFieldsProofs.ComplexesToMatrices
