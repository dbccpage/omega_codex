import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisAction.Part26

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem exists_conjugate_mem_OL (τ : ℂ ≃+* ℂ) (S S' : Set ℂ) (t : Lf S ≃ Lf S')
    (ht : ∀ z, (t z).1 = τ z.1) :
    ∀ f ∈ LineFunctionAlgebra S, ∃ f' ∈ LineFunctionAlgebra S', ∀ x, f' (t x) = τ (f x) := by
  apply exists_conjugate_mem_adjoin
  rintro f (hf | ⟨s, hs, hf⟩)
  · refine ⟨⟨fun w => w.1, continuous_subtype_val⟩, Algebra.subset_adjoin (Or.inl fun z => rfl),
      fun x => ?_⟩
    simp [ht, hf]
  · have hs' : τ s ∈ S' := by
      by_contra hn
      have e := ht (t.symm ⟨τ s, hn⟩)
      rw [Equiv.apply_symm_apply] at e
      have e2 : (t.symm ⟨τ s, hn⟩).1 = s := τ.injective e.symm
      exact (t.symm ⟨τ s, hn⟩).2 (by rw [e2]; exact hs)
    have hne : ∀ w : Lf S', w.1 - τ s ≠ 0 := fun w h => w.2 (sub_eq_zero.mp h ▸ hs')
    refine ⟨⟨fun w => (w.1 - τ s)⁻¹, (continuous_subtype_val.sub continuous_const).inv₀ hne⟩,
      Algebra.subset_adjoin (Or.inr ⟨τ s, hs', fun w => inv_mul_cancel₀ (hne w)⟩), fun x => ?_⟩
    have hx : f x = (x.1 - s)⁻¹ := eq_inv_of_mul_eq_one_left (hf x)
    simp [ht, hx, map_inv₀, map_sub]

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
