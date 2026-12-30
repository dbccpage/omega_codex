import Gln.ArtinConjecture.AllFields.RigidSpaces.RieszProjector
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.ComplexEndomorphismFinite
open CategoryTheory ArtinAllFields.OperatorCalculus ArtinAllFields.OperatorCalculus.Mod

variable {B : Type} [CommRing B] [IsNoetherianRing B]

theorem finite_end (P : Cx B) (S : Finset ℤ) [∀ i, Module.Free B (P.X i)] [∀ i, Module.Finite B (P.X i)]
    (z : ∀ i ∉ S, Subsingleton (P.X i)) : Module.Finite B (P ⟶ P) := by
  let L : (P ⟶ P) →ₗ[B] ((i : S) → (P.X i →ₗ[B] P.X i)) :=
    { toFun := fun f i => (f.f i).hom
      map_add' := fun f g => by ext; simp
      map_smul' := fun c f => by ext; simp }
  refine Module.Finite.of_injective L fun f g e => HomologicalComplex.hom_ext _ _ fun i => ?_
  by_cases h : i ∈ S
  · exact ModuleCat.hom_ext (congrFun e ⟨i, h⟩)
  · have := z i h
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)

omit [IsNoetherianRing B] in
theorem finite_ho {P X : Cx B} (he : HomotopyEquiv P X) [Module.Finite B (P ⟶ P)] : Module.Finite B (HomotopyEnd X) := by
  let T : (P ⟶ P) →ₗ[B] HomotopyEnd X := press he.inv he.hom ∘ₗ (clHom (Z := P)).toLinearMap
  refine Module.Finite.of_surjective T fun c => ?_
  obtain ⟨g, rfl⟩ := cl_surj c
  refine ⟨he.hom ≫ g ≫ he.inv, ?_⟩
  have a := HomotopyCategory.eq_of_homotopy _ _ he.homotopyInvHomId
  change (ho B).map he.inv ≫ (ho B).map (he.hom ≫ g ≫ he.inv) ≫ (ho B).map he.hom = (ho B).map g
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc, a, CategoryTheory.Functor.map_id, Category.id_comp, ← Functor.map_comp, a, CategoryTheory.Functor.map_id, Category.comp_id]

end ArtinAllFieldsProofs.ComplexEndomorphismFinite
