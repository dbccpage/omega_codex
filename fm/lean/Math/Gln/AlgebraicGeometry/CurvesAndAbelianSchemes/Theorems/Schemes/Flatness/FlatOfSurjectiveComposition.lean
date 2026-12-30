import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib
section
namespace FermatProofs.S_Module_Flat_of_flat_of_faithfullyFlat_right

set_option autoImplicit false

open TensorProduct

namespace Module p2m_export "Module" "Flat Flat.iff_lTensor_preserves_injective_linearMap Injective FaithfullyFlat FaithfullyFlat.lTensor_injective_iff_injective Flat.lTensor_preserves_injective_linearMap" namespace Flat p2m_export "Module.Flat" "iff_lTensor_preserves_injective_linearMap baseChange lTensor_preserves_injective_linearMap" end Module.Flat
p2m_open_scoped "Module Module.Flat" in

theorem Module.Flat.of_flat_of_faithfullyFlat_right_aux (R S T : Type*) [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Module.FaithfullyFlat S T] [Module.Flat R T] : Module.Flat R S := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N P _ _ _ _ f hf
  rw [← LinearMap.baseChange_eq_ltensor,
    ← Module.FaithfullyFlat.lTensor_injective_iff_injective S T]
  have key : ∀ x, TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T P
      (((f.baseChange S).lTensor T) x) =
      f.lTensor T (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T N x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul t y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul s n => simp [LinearMap.lTensor_tmul, LinearMap.baseChange_tmul]
  have hT : Function.Injective (f.lTensor T) := Module.Flat.lTensor_preserves_injective_linearMap f hf
  have : Function.Injective (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T P ∘
      ((f.baseChange S).lTensor T)) := by
    rw [show (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T P ∘
        ((f.baseChange S).lTensor T) : _ → _) =
        f.lTensor T ∘ TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T N from funext key]
    exact hT.comp (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T N).injective
  exact this.of_comp

theorem solution (R S T : Type*) [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Module.FaithfullyFlat S T] [Module.Flat R T] : Module.Flat R S :=
  Module.Flat.of_flat_of_faithfullyFlat_right_aux R S T
end S_Module_Flat_of_flat_of_faithfullyFlat_right
end FermatProofs
end
section

set_option autoImplicit false

open TensorProduct

theorem Module.Flat.of_flat_of_faithfullyFlat_right (R S T : Type*) [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Module.FaithfullyFlat S T] [Module.Flat R T] : Module.Flat R S := by p2m_exact_reverting @_root_.FermatProofs.S_Module_Flat_of_flat_of_faithfullyFlat_right.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Flat_of_comp_of_isAffineHom_of_flat_of_surjective

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Flat_of_comp_of_isAffineHom_of_flat_of_surjective.AlgebraicGeometry TensorProduct"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Surjective Scheme.Hom Scheme.Hom.appLE_comp_appLE IsAffineOpen.SpecMap_appLE_fromSpec Spec Spec.map Scheme Flat HasRingHomProperty.appLE HasRingHomProperty.iff_appLE IsAffineOpen IsAffineHom HasRingHomProperty Scheme.Hom.comp_apply"
p2m_open "AlgebraicGeometry"

namespace Flat p2m_export "AlgebraicGeometry.Flat" "comp" end Flat
p2m_open_scoped "AlgebraicGeometry.Flat" in
set_option backward.isDefEq.respectTransparency false in

theorem Flat.of_comp_aux {X Y S : Scheme.{u}} (σ : X ⟶ Y) (y : Y ⟶ S)
    [hc : Flat (σ ≫ y)] [IsAffineHom σ] [Flat σ] [Surjective σ] : Flat y := by
  rw [HasRingHomProperty.iff_appLE (P := @Flat)]
  intro W V e

  let U : X.affineOpens := ⟨σ ⁻¹ᵁ (V : Y.Opens), V.2.preimage σ⟩
  have eU : (U : X.Opens) ≤ σ ⁻¹ᵁ (V : Y.Opens) := le_rfl
  have eWU : (U : X.Opens) ≤ (σ ≫ y) ⁻¹ᵁ (W : S.Opens) := fun x hx => e hx
  let φ := y.appLE W V e
  let ψ := σ.appLE V U eU
  have hcomp : φ ≫ ψ = (σ ≫ y).appLE W U eWU := Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  have hAC : ((σ ≫ y).appLE W U eWU).hom.Flat := HasRingHomProperty.appLE @Flat (σ ≫ y) hc W U eWU
  have hψflat : ψ.hom.Flat := HasRingHomProperty.appLE @Flat σ inferInstance V U eU

  have hψsurj : Function.Surjective (PrimeSpectrum.comap ψ.hom) := by
    intro p
    obtain ⟨x, hx⟩ := σ.surjective (V.2.fromSpec p)
    have hxU : x ∈ (U : X.Opens) := by
      change σ x ∈ (V : Y.Opens)
      rw [hx]
      exact V.2.range_fromSpec.le ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ := U.2.range_fromSpec.ge hxU
    refine ⟨q, V.2.isOpenImmersion_fromSpec.base_open.injective ?_⟩
    change V.2.fromSpec (Spec.map ψ q) = V.2.fromSpec p
    rw [← hx, ← Scheme.Hom.comp_apply, IsAffineOpen.SpecMap_appLE_fromSpec σ V.2 U.2 eU,
      Scheme.Hom.comp_apply]
  have hψ : ψ.hom.FaithfullyFlat :=
    RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨hψflat, hψsurj⟩

  rw [← hcomp, CommRingCat.hom_comp] at hAC
  algebraize [φ.hom, ψ.hom, ψ.hom.comp φ.hom]
  exact Module.Flat.of_flat_of_faithfullyFlat_right Γ(S, W) Γ(Y, V) Γ(X, U)

end AlgebraicGeometry

theorem solution {X Y S : Scheme.{u}}
    (σ : X ⟶ Y) (y : Y ⟶ S) [Flat (σ ≫ y)] [IsAffineHom σ] [Flat σ] [Surjective σ] : Flat y :=
  AlgebraicGeometry.Flat.of_comp_aux σ y
end S_AlgebraicGeometry_Flat_of_comp_of_isAffineHom_of_flat_of_surjective
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

theorem AlgebraicGeometry.Flat.of_comp_of_isAffineHom_of_flat_of_surjective {X Y S : Scheme.{u}}
    (σ : X ⟶ Y) (y : Y ⟶ S) [Flat (σ ≫ y)] [IsAffineHom σ] [Flat σ] [Surjective σ] : Flat y := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Flat_of_comp_of_isAffineHom_of_flat_of_surjective.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Flat_of_comp_of_flat_of_surjective

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EAlpha

theorem surjective_specMap_stalkMap {X U : Scheme.{u}} (c : X ⟶ U) [Flat c] (x : ↥X) :
    Surjective (Spec.map (c.stalkMap x)) := by
  letI : Algebra (U.presheaf.stalk (c.base x)) (X.presheaf.stalk x) := (c.stalkMap x).hom.toAlgebra
  haveI : Module.Flat (U.presheaf.stalk (c.base x)) (X.presheaf.stalk x) := Flat.stalkMap c x
  haveI : IsLocalHom (algebraMap (U.presheaf.stalk (c.base x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (c.stalkMap x).hom)
  haveI : Module.FaithfullyFlat (U.presheaf.stalk (c.base x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact (surjective_iff (Spec.map (c.stalkMap x))).mpr PrimeSpectrum.comap_surjective_of_faithfullyFlat

theorem main {X U Y : Scheme.{u}} (c : X ⟶ U) [Flat c] [Surjective c] (p : U ⟶ Y) [Flat (c ≫ p)] :
    Flat p := by
  refine Flat.of_stalkMap p fun u => ?_
  obtain ⟨x, rfl⟩ := c.surjective u
  have hcomp : ((c ≫ p).stalkMap x).hom.Flat := Flat.stalkMap (c ≫ p) x
  rw [Scheme.Hom.stalkMap_comp] at hcomp
  haveI h1 : Flat (Spec.map (c.stalkMap x)) := Flat.SpecMap_iff.2 (Flat.stalkMap c x)
  haveI h2 : Surjective (Spec.map (c.stalkMap x)) := surjective_specMap_stalkMap c x
  haveI h3 : Flat (Spec.map (c.stalkMap x) ≫ Spec.map (p.stalkMap (c.base x))) := by
    rw [← Spec.map_comp]; exact Flat.SpecMap_iff.2 hcomp
  exact Flat.SpecMap_iff.1
    (AlgebraicGeometry.Flat.of_comp_of_isAffineHom_of_flat_of_surjective (Spec.map (c.stalkMap x))
      (Spec.map (p.stalkMap (c.base x))))

end EAlpha

theorem solution {X U Y : Scheme.{u}} (c : X ⟶ U) [Flat c]
    [Surjective c] (p : U ⟶ Y) [Flat (c ≫ p)] : Flat p :=
  EAlpha.main c p
end S_AlgebraicGeometry_Flat_of_comp_of_flat_of_surjective
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u
theorem AlgebraicGeometry.Flat.of_comp_of_flat_of_surjective {X U Y : Scheme.{u}} (c : X ⟶ U) [Flat c]
    [Surjective c] (p : U ⟶ Y) [Flat (c ≫ p)] : Flat p := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Flat_of_comp_of_flat_of_surjective.solution
end
