import Gln.ArtinConjecture.GaloisFields.Families.LevelComplex.Defs
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix CategoryTheory ArtinSoluble ArtinSoluble.Z ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelComplexHeckeMatrices

theorem transZ_holds : TransZ := by
  intro K _ N U R M M' _ _ _ _ _ ρ ρ' Φ hΦ
  let e : EquivariantFunctions₃ U ρ ≃ₗ[R] EquivariantFunctions₃ U ρ' :=
    { toFun := fun f => ⟨fun g => Φ (f.1 g), fun u g => by
        show Φ (f.1 (g * u)) = ρ' u⁻¹ (Φ (f.1 g))
        rw [f.2 u g, hΦ]⟩
      map_add' := fun f f' => Subtype.ext (funext fun g => map_add Φ _ _)
      map_smul' := fun r f => Subtype.ext (funext fun g => map_smul Φ _ _)
      invFun := fun f => ⟨fun g => Φ.symm (f.1 g), fun u g => by
        show Φ.symm (f.1 (g * u)) = ρ u⁻¹ (Φ.symm (f.1 g))
        apply Φ.injective
        rw [hΦ, Φ.apply_symm_apply, Φ.apply_symm_apply]
        exact f.2 u g⟩
      left_inv := fun f => Subtype.ext (funext fun g => Φ.symm_apply_apply _)
      right_inv := fun f => Subtype.ext (funext fun g => Φ.apply_symm_apply _) }
  let E0 : (EquivariantFunctionsRep₂ U ρ).Equiv (EquivariantFunctionsRep₂ U ρ') := Representation.Equiv.mk e (fun γ => by
    ext f g
    rfl)
  refine ⟨(groupCohomology.cochainsFunctor R (GL (Fin N) K)).mapIso (Rep.mkIso E0), ?_⟩
  intro w j t ht ϖ hϖ q c γ g
  have hm : ∀ {α : Type} (F : α → M), Φ (∑ᶠ i, F i) = ∑ᶠ i, Φ (F i) := fun F => Φ.toAddEquiv.map_finsum F
  have hm' : ∀ {P : Prop} (F : P → M), Φ (∑ᶠ i, F i) = ∑ᶠ i, Φ (F i) := fun F => Φ.toAddEquiv.map_finsum F
  have := ht ϖ hϖ q (fun x => e.symm (c x)) γ g
  change Φ ((((t.f q).hom (fun x => e.symm (c x))) γ).1 g) = _
  rw [this, hm]
  congr 1
  funext h
  rw [hm']
  congr 1
  funext _
  exact Φ.apply_symm_apply _

end ArtinGaloisProofs.LevelComplexHeckeMatrices
