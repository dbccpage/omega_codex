import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisAction.Part28

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem exists_conjugate_mem_OM (τ : ℂ ≃+* ℂ) (I : Type) (t : M I ≃ M I)
    (ht : ∀ a a' : PlaneConfiguration I, (∀ i, a'.1 i = τ (a.1 i)) → t (mk a) = mk a') :
    ∀ f ∈ ModuliFunctionAlgebra I, ∃ f' ∈ ModuliFunctionAlgebra I, ∀ x, f' (t x) = τ (f x) := by
  apply exists_conjugate_mem_adjoin
  rintro f ⟨i, j, k, l, hkl, hf⟩
  refine ⟨DifferenceRatio i j k l hkl, Algebra.subset_adjoin ⟨i, j, k, l, hkl, fun a => ?_⟩, fun x => ?_⟩
  · rw [differenceRatio_mk]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr (a.2.ne hkl))
  · obtain ⟨a, rfl⟩ := Quot.exists_rep x
    change DifferenceRatio i j k l hkl (t (mk a)) = τ (f (mk a))
    rw [ht a ⟨fun m => τ (a.1 m), τ.injective.comp a.2⟩ (fun _ => rfl), differenceRatio_mk,
      eq_div_of_mul_eq (sub_ne_zero.mpr (a.2.ne hkl)) (hf a)]
    simp [map_div₀, map_sub]

def ModuliConjugation (σ : ℂ ≃+* ℂ) (I : Type) : M I → M I :=
  Quotient.map (sa := affineSetoid I) (sb := affineSetoid I)
    (fun a => ⟨fun i => σ (a.1 i), σ.injective.comp a.2⟩) (fun a b h => by
      obtain ⟨c, d, hc, e⟩ := h
      exact ⟨σ c, σ d, (map_ne_zero σ).mpr hc, fun i => by simp [e]⟩)

theorem moduliConjugation_mk (σ : ℂ ≃+* ℂ) (I : Type) (a : PlaneConfiguration I) :
    ModuliConjugation σ I (mk a) = mk ⟨fun i => σ (a.1 i), σ.injective.comp a.2⟩ := rfl

theorem exists_equiv_mk_of_ringEquiv (τ : ℂ ≃+* ℂ) (I : Type) : ∃ t : M I ≃ M I,
    ∀ a a' : PlaneConfiguration I, (∀ i, a'.1 i = τ (a.1 i)) → t (mk a) = mk a' := by
  refine ⟨⟨ModuliConjugation τ I, ModuliConjugation τ.symm I, fun x => ?_, fun x => ?_⟩, fun a a' h => ?_⟩
  · obtain ⟨a, rfl⟩ := Quot.exists_rep x
    change ModuliConjugation τ.symm I (ModuliConjugation τ I (mk a)) = mk a
    rw [moduliConjugation_mk, moduliConjugation_mk]
    exact congrArg mk (Subtype.ext (funext fun i => τ.symm_apply_apply _))
  · obtain ⟨a, rfl⟩ := Quot.exists_rep x
    change ModuliConjugation τ I (ModuliConjugation τ.symm I (mk a)) = mk a
    rw [moduliConjugation_mk, moduliConjugation_mk]
    exact congrArg mk (Subtype.ext (funext fun i => τ.apply_symm_apply _))
  · change ModuliConjugation τ I (mk a) = mk a'
    rw [moduliConjugation_mk]
    exact congrArg mk (Subtype.ext (funext fun i => (h i).symm))

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
