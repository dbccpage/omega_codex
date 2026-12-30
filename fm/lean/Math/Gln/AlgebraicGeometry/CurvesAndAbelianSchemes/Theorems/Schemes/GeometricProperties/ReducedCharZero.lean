import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.ReducedPerfectField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_geometricallyReduced_pullback_snd_specMap_of_isReduced_of_charZero

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace GenericFibreReducedSol

variable {𝒪₀ : Type u} [CommRing 𝒪₀] (K₀ : Type u) [CommRing K₀] [Algebra 𝒪₀ K₀]

theorem isReduced_pullback_of_isAffine (M : Submonoid 𝒪₀) [IsLocalization M K₀]
    (U : Scheme.{u}) [IsAffine U] [IsReduced U]
    (g : U ⟶ Spec (CommRingCat.of 𝒪₀)) :
    IsReduced (pullback g (Spec.map (CommRingCat.ofHom (algebraMap 𝒪₀ K₀)))) := by

  set ψ : CommRingCat.of 𝒪₀ ⟶ Γ(U, ⊤) := Spec.preimage (U.isoSpec.inv ≫ g) with hψ
  have hg : g = U.isoSpec.hom ≫ Spec.map ψ := by
    rw [hψ, Spec.map_preimage, Iso.hom_inv_id_assoc]
  letI : Algebra 𝒪₀ Γ(U, ⊤) := ψ.hom.toAlgebra
  have hψ' : Spec.map (CommRingCat.ofHom (algebraMap 𝒪₀ Γ(U, ⊤))) = Spec.map ψ := rfl

  haveI : _root_.IsReduced (Γ(U, ⊤) ⊗[𝒪₀] K₀) :=
    isReduced_localizationPreserves (Algebra.algebraMapSubmonoid Γ(U, ⊤) M) (Γ(U, ⊤) ⊗[𝒪₀] K₀) inferInstance
  haveI : IsReduced (pullback (Spec.map (CommRingCat.ofHom (algebraMap 𝒪₀ Γ(U, ⊤))))
      (Spec.map (CommRingCat.ofHom (algebraMap 𝒪₀ K₀)))) :=
    isReduced_of_isOpenImmersion (pullbackSpecIso 𝒪₀ Γ(U, ⊤) K₀).hom

  let cmp := pullback.map g (Spec.map (CommRingCat.ofHom (algebraMap 𝒪₀ K₀)))
    (Spec.map (CommRingCat.ofHom (algebraMap 𝒪₀ Γ(U, ⊤)))) (Spec.map (CommRingCat.ofHom (algebraMap 𝒪₀ K₀)))
    U.isoSpec.hom (𝟙 _) (𝟙 _) (by rw [hψ', Category.comp_id, hg]) (by simp)
  exact isReduced_of_isOpenImmersion cmp

end GenericFibreReducedSol

theorem solution
    (𝒪₀ : Type u) [CommRing 𝒪₀] [IsDomain 𝒪₀] [CharZero 𝒪₀]
    (K₀ : Type u) [Field K₀] [Algebra 𝒪₀ K₀] [IsFractionRing 𝒪₀ K₀]
    (𝒳₀ : Scheme.{u}) (f₀ : 𝒳₀ ⟶ Spec (CommRingCat.of 𝒪₀)) [IsReduced 𝒳₀] [LocallyOfFiniteType f₀] :
    GeometricallyReduced (Limits.pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap 𝒪₀ K₀)))) := by
  haveI : CharZero K₀ := charZero_of_injective_algebraMap (IsFractionRing.injective 𝒪₀ K₀)

  haveI : IsReduced (pullback f₀ (Spec.map (CommRingCat.ofHom (algebraMap 𝒪₀ K₀)))) := by
    let 𝒰 := Scheme.Pullback.openCoverOfLeft 𝒳₀.affineCover f₀ (Spec.map (CommRingCat.ofHom (algebraMap 𝒪₀ K₀)))
    haveI : ∀ i, IsReduced (𝒰.X i) := fun i => by
      haveI : IsReduced (𝒳₀.affineCover.X i) := isReduced_of_isOpenImmersion (𝒳₀.affineCover.f i)
      exact GenericFibreReducedSol.isReduced_pullback_of_isAffine K₀ (nonZeroDivisors 𝒪₀) (𝒳₀.affineCover.X i)
        (𝒳₀.affineCover.f i ≫ f₀)
    exact IsReduced.of_openCover (X := pullback f₀ _) 𝒰
  exact AlgebraicGeometry.GeometricallyReduced.of_isReduced_of_perfectField _
end S_AlgebraicGeometry_geometricallyReduced_pullback_snd_specMap_of_isReduced_of_charZero
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.geometricallyReduced_pullback_snd_specMap_of_isReduced_of_charZero
    (𝒪₀ : Type u) [CommRing 𝒪₀] [IsDomain 𝒪₀] [CharZero 𝒪₀]
    (K₀ : Type u) [Field K₀] [Algebra 𝒪₀ K₀] [IsFractionRing 𝒪₀ K₀]
    (𝒳₀ : Scheme.{u}) (f₀ : 𝒳₀ ⟶ Spec (CommRingCat.of 𝒪₀)) [IsReduced 𝒳₀] [LocallyOfFiniteType f₀] :
    GeometricallyReduced (Limits.pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap 𝒪₀ K₀)))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_geometricallyReduced_pullback_snd_specMap_of_isReduced_of_charZero.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_geometricallyReduced_of_isReduced_of_charZero

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    (k : Type) [Field k] [CharZero k] {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType g] [IsReduced X] :
    GeometricallyReduced g := by

  have h := AlgebraicGeometry.geometricallyReduced_pullback_snd_specMap_of_isReduced_of_charZero k k X g

  have hι : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _ := by
    rw [show algebraMap k k = RingHom.id k from rfl, CommRingCat.ofHom_id]; exact Spec.map_id _
  haveI : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by rw [hι]; infer_instance

  have hcond := pullback.condition (f := g) (g := Spec.map (CommRingCat.ofHom (algebraMap k k)))
  have h1 : GeometricallyReduced (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap k k))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
    rw [GeometricallyReduced.eq_geometrically] at h ⊢
    exact (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 h
  rw [← hcond] at h1
  rw [GeometricallyReduced.eq_geometrically] at h1 ⊢
  exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).1 h1
end S_AlgebraicGeometry_geometricallyReduced_of_isReduced_of_charZero
end FermatProofs
end
section

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry~geometricallyReduced_pullback_snd_specMap_of_isReduced_of_charZero"

theorem AlgebraicGeometry.geometricallyReduced_of_isReduced_of_charZero
    (k : Type) [Field k] [CharZero k] {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType g] [IsReduced X] :
    GeometricallyReduced g := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_geometricallyReduced_of_isReduced_of_charZero.solution
end
