import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.DimensionBound

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open PadicSections.B

theorem finrank_riemannRochSpace_add_le {k F : Type} [Field k] [Field F] [Algebra k F] (hF : IsFunField k F)
    (G : HDiv k F) : ∀ D : HDiv k F, 0 ≤ G → FiniteDimensional k (LSp (D + G)) →
      FiniteDimensional k (LSp D) ∧
        (Module.finrank k (LSp (D + G)) : ℤ) ≤ Module.finrank k (LSp D) + G.deg := by
  induction G using Finsupp.induction with
  | zero => intro D _ h; rw [add_zero] at h ⊢; exact ⟨h, by simp [HDiv.deg]⟩
  | single_add a b f ha hb ih =>
    intro D hG h
    have hfa : f a = 0 := Finsupp.notMem_support_iff.1 ha
    have hb0 : 0 ≤ b := by
      have := hG a
      simpa [hfa] using this
    have hf0 : 0 ≤ f := by
      intro y
      have := hG y
      by_cases hy : y = a
      · subst hy; simp [hfa]
      · simpa [Finsupp.single_apply, Ne.symm hy] using this
    have e1 : D + (Finsupp.single a b + f) = (D + Finsupp.single a b) + f := by abel
    rw [e1] at h
    obtain ⟨h1, h2⟩ := ih (D + Finsupp.single a b) hf0 h
    have hbn : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb0
    have h1' : FiniteDimensional k (LSp (D + Finsupp.single a ((b.toNat : ℕ) : ℤ))) := by rwa [hbn]
    obtain ⟨h3, h4⟩ := finrank_riemannRochSpace_add_single_le hF D a b.toNat h1'
    rw [hbn] at h4
    refine ⟨h3, ?_⟩
    rw [e1, divisor_deg_add, divisor_deg_single]
    linarith

theorem riemannRochDimensionDrop_holds : RiemannRochDimensionDrop := by
  intro k F _ _ _ _ hF D E hDE hE
  have hG : 0 ≤ E - D := fun y => by simpa using sub_nonneg.2 (hDE y)
  have e : D + (E - D) = E := by abel
  have h := finrank_riemannRochSpace_add_le hF (E - D) D hG (by rwa [e])
  rw [e] at h
  refine ⟨h.1, ?_⟩
  have hd : (E - D).deg = E.deg - D.deg := by
    have := divisor_deg_add D (E - D)
    rw [e] at this
    linarith
  rw [← hd]
  exact h.2

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
