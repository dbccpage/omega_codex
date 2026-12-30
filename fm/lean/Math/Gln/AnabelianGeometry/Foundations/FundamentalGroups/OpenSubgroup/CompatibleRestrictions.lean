import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.RestrictionStatement

noncomputable section

namespace PadicSections
namespace G

open B

section AgreeingRestrictions

variable {A K₁ K₂ : Type*} [Field A] [Field K₁] [Field K₂] [Algebra K₁ A] [Algebra K₂ A]
  {E₁ : IntermediateField K₁ A} {E₂ : IntermediateField K₂ A}

theorem symm_agree_of_restrictions_agree (inc : ∀ y, y ∈ E₁ → y ∈ E₂) (f : E₁ ≃+* E₁) (F : E₂ ≃+* E₂)
    (hf : ∀ (y : A) (h1 : y ∈ E₁) (h2 : y ∈ E₂), ((f ⟨y, h1⟩ : E₁) : A) = F ⟨y, h2⟩)
    (y : A) (h1 : y ∈ E₁) (h2 : y ∈ E₂) :
    ((f.symm ⟨y, h1⟩ : E₁) : A) = F.symm ⟨y, h2⟩ := by
  have e := hf (f.symm ⟨y, h1⟩ : E₁) (f.symm ⟨y, h1⟩).2 (inc _ (f.symm ⟨y, h1⟩).2)
  have e2 : f ⟨((f.symm ⟨y, h1⟩ : E₁) : A), (f.symm ⟨y, h1⟩).2⟩ = ⟨y, h1⟩ :=
    RingEquiv.apply_symm_apply f _
  rw [e2] at e
  have e3 : (⟨y, h2⟩ : E₂) = F ⟨((f.symm ⟨y, h1⟩ : E₁) : A), inc _ (f.symm ⟨y, h1⟩).2⟩ :=
    Subtype.ext e
  rw [e3, RingEquiv.symm_apply_apply]

theorem conj_of_restrictions_agree (inc : ∀ y, y ∈ E₁ → y ∈ E₂) (f : E₁ ≃+* E₁) (F : E₂ ≃+* E₂)
    (hf : ∀ (y : A) (h1 : y ∈ E₁) (h2 : y ∈ E₂), ((f ⟨y, h1⟩ : E₁) : A) = F ⟨y, h2⟩)
    (a a1 : E₁ ≃ₐ[K₁] E₁) (b b1 : E₂ ≃ₐ[K₂] E₂)
    (ha : ∀ (y : A) (h1 : y ∈ E₁) (h2 : y ∈ E₂), ((a ⟨y, h1⟩ : E₁) : A) = b ⟨y, h2⟩)
    (ha1 : ∀ (y : A) (h1 : y ∈ E₁) (h2 : y ∈ E₂), ((a1 ⟨y, h1⟩ : E₁) : A) = b1 ⟨y, h2⟩)
    (hb : ∀ x, b1 x = F (b (F.symm x))) (x : E₁) : a1 x = f (a (f.symm x)) := by
  obtain ⟨y, h1⟩ := x
  have h2 := inc y h1
  apply Subtype.ext
  rw [ha1 y h1 h2, hb]
  have hz : (⟨((f.symm ⟨y, h1⟩ : E₁) : A), inc _ (f.symm ⟨y, h1⟩).2⟩ : E₂) = F.symm ⟨y, h2⟩ :=
    Subtype.ext (symm_agree_of_restrictions_agree inc f F hf y h1 h2)
  have e1 := hf ((a (f.symm ⟨y, h1⟩) : E₁) : A) (a (f.symm ⟨y, h1⟩)).2
    (inc _ (a (f.symm ⟨y, h1⟩)).2)
  have e4 := ha ((f.symm ⟨y, h1⟩ : E₁) : A) (f.symm ⟨y, h1⟩).2 (inc _ (f.symm ⟨y, h1⟩).2)
  have e5 : (⟨((a (f.symm ⟨y, h1⟩) : E₁) : A), inc _ (a (f.symm ⟨y, h1⟩)).2⟩ : E₂) =
      b (F.symm ⟨y, h2⟩) := by
    rw [← hz]
    exact Subtype.ext e4
  rw [← e5]
  exact e1.symm

end AgreeingRestrictions

section InertiaClosureImage

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}
  {S : Set (HPlace k L)} {S' : Set (HPlace k' L')}

theorem map_mem_inertiaClosureSubgroup (e : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S')
    (he : ∀ I ∈ towerInertiaGroupsOverSet l S, I.map e.toMulEquiv.toMonoidHom ∈ towerInertiaGroupsOverSet l S')
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (g : towerGaloisGroup₂ k L A l S) (hg : g ∈ inertiaClosureSubgroup H) :
    e g ∈ inertiaClosureSubgroup (H.map e.toMulEquiv.toMonoidHom) := by
  unfold inertiaClosureSubgroup at *
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe] at hg ⊢
  refine closure_mono ?_ (image_closure_subset_closure_image e.continuous ⟨g, hg, rfl⟩)
  rintro _ ⟨x, hx, rfl⟩
  have hx' : e.toMulEquiv.toMonoidHom x ∈
      (Subgroup.closure (⋃ I ∈ towerInertiaGroupsOverSet l S, ((I ⊓ H : Subgroup (towerGaloisGroup₂ k L A l S)) : Set _))).map
        e.toMulEquiv.toMonoidHom := ⟨x, hx, rfl⟩
  rw [MonoidHom.map_closure] at hx'
  refine Subgroup.closure_mono ?_ hx'
  rintro _ ⟨z, hz, rfl⟩
  simp only [Set.mem_iUnion] at hz
  obtain ⟨I, hI, hzI⟩ := hz
  rw [SetLike.mem_coe, Subgroup.mem_inf] at hzI
  refine Set.mem_iUnion₂.2 ⟨I.map e.toMulEquiv.toMonoidHom, he I hI, ?_⟩
  rw [SetLike.mem_coe, Subgroup.mem_inf]
  exact ⟨⟨z, hzI.1, rfl⟩, ⟨z, hzI.2, rfl⟩⟩

end InertiaClosureImage

end G
end PadicSections

end
