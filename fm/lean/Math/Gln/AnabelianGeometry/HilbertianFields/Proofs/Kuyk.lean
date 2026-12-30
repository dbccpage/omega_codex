import Gln.AnabelianGeometry.HilbertianFields.RootlessEquivalenceStatement
set_option autoImplicit false

theorem HilbertianFields.HilbertianProofs.kuykTheorem_of_tiedRange (h : HilbertianFields.HilbertianOfTiedRange) : HilbertianFields.KuykTheorem := by
  intro K M _ _ _ _ hK
  refine h K M M hK ?_
  by_cases hm : ∃ (c : M ≃ₐ[K] M) (y : M), c • y ≠ y
  · obtain ⟨c, y, hc⟩ := hm
    refine ⟨{y}, ∅, fun z _ => ⟨z, rfl⟩, fun x _ a _ ha => ?_⟩
    have h1 := ha c ⟨y, Finset.mem_singleton_self y, hc⟩
    have h2 : a * c = c * a := IsMulCommutative.is_comm.comm a c
    rw [← mul_smul, h2, mul_smul] at h1
    exact MulAction.injective c h1
  · refine ⟨∅, ∅, fun z _ => ⟨z, rfl⟩, fun x _ a _ _ => ?_⟩
    by_contra hx
    exact hm ⟨a, x, hx⟩
