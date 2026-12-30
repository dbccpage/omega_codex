import Mathlib

noncomputable section

namespace PadicSections
namespace G

section

variable {L A K : Type} [Field L] [Field A] [Algebra L A] [Field K] [Algebra K A]

def compositumOverImage (E F : IntermediateField L A) (hF : ∀ x : K, algebraMap K A x ∈ F) :
    IntermediateField K A :=
  (E ⊔ F).toSubfield.toIntermediateField
    (fun x => (le_sup_right : F ≤ E ⊔ F) (hF x))

theorem compositumOverImage_mem (E F : IntermediateField L A) (hF : ∀ x : K, algebraMap K A x ∈ F)
    (y : A) : y ∈ compositumOverImage E F hF ↔ y ∈ E ⊔ F := Iff.rfl

theorem isGalois_compositum_finrank_dvd (E F : IntermediateField L A) [FiniteDimensional L E] [IsGalois L E]
    [FiniteDimensional L F] (hF : ∀ x : K, algebraMap K A x ∈ F)
    (hFs : ∀ y ∈ F, ∃ x : K, algebraMap K A x = y) :
    FiniteDimensional K (compositumOverImage E F hF) ∧ IsGalois K (compositumOverImage E F hF) ∧
      Module.finrank K (compositumOverImage E F hF) ∣ Module.finrank L E := by
  let M := E ⊔ F
  let E₁ : IntermediateField L M := IntermediateField.restrict (le_sup_left : E ≤ M)
  let F₁ : IntermediateField L M := IntermediateField.restrict (le_sup_right : F ≤ M)
  have hsup : E₁ ⊔ F₁ = ⊤ := by
    rw [← IntermediateField.lift_inj, IntermediateField.lift_sup, IntermediateField.lift_restrict,
      IntermediateField.lift_restrict, IntermediateField.lift_top]
  let eE := IntermediateField.restrictAlgEquiv (le_sup_left : E ≤ M)
  have : FiniteDimensional L E₁ := LinearEquiv.finiteDimensional eE.toLinearEquiv
  have : IsGalois L E₁ := IsGalois.of_algEquiv eE
  have : IsGalois F₁ M := IsGalois.sup_right E₁ F₁ hsup
  have : FiniteDimensional L M := IntermediateField.finiteDimensional_sup E F
  have : FiniteDimensional F₁ M := Module.Finite.of_restrictScalars_finite L F₁ M
  have hinjK : Function.Injective (algebraMap K A) := (algebraMap K A).injective
  let f0 : K →+* F₁ :=
    { toFun := fun x => ⟨⟨algebraMap K A x, (le_sup_right : F ≤ M) (hF x)⟩,
        (IntermediateField.mem_restrict _ _).2 (hF x)⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hf0 : Function.Bijective f0 := by
    refine ⟨fun a b hab => hinjK ?_, fun y => ?_⟩
    · have := congrArg (fun z : F₁ => ((z : M) : A)) hab
      simpa [f0] using this
    · obtain ⟨x, hx⟩ := hFs ((y : M) : A) ((IntermediateField.mem_restrict _ _).1 y.2)
      exact ⟨x, by ext; simp [f0, hx]⟩
  let f : K ≃+* F₁ := RingEquiv.ofBijective f0 hf0
  let g : M ≃+* compositumOverImage E F hF :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      map_mul' := fun a b => rfl
      map_add' := fun a b => rfl }
  have hcomp : (algebraMap K (compositumOverImage E F hF)).comp f.symm.toRingHom =
      (g : M →+* compositumOverImage E F hF).comp (algebraMap F₁ M) := by
    ext y
    obtain ⟨x, rfl⟩ := f.surjective y
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
    rfl
  have hrank : Module.finrank K (compositumOverImage E F hF) = Module.finrank F₁ M :=
    (Algebra.finrank_eq_of_equiv_equiv f.symm g hcomp).symm
  refine ⟨?_, IsGalois.of_equiv_equiv (f := f.symm) (g := g) hcomp, ?_⟩
  · apply Module.finite_of_finrank_pos
    rw [hrank]
    exact Module.finrank_pos
  · rw [hrank, ← IsGalois.card_aut_eq_finrank F₁ M, eE.toLinearEquiv.finrank_eq,
      ← IsGalois.card_aut_eq_finrank L E₁]
    exact Subgroup.card_dvd_of_injective _ (IntermediateField.restrictRestrictAlgEquivMapHom_injective _ _ hsup)

end

end G
end PadicSections

end
