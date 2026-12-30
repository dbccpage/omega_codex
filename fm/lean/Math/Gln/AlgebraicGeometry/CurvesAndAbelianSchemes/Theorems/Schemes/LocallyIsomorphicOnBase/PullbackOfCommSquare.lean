import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_LocIsoOnBase_pullback_of_comp_eq

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Polarisation

universe u

theorem solution
    {S S' : Type u} [CommRing S] [CommRing S'] {X Y : Scheme.{u}}
    {g : X ⟶ Spec (CommRingCat.of S)} (g' : Y ⟶ Spec (CommRingCat.of S')) (h : Y ⟶ X)
    (φ : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (comm : h ≫ g = g' ≫ φ)
    {M M' : X.Modules} (hM : LocIsoOnBase g M M') :
    LocIsoOnBase g' ((Scheme.Modules.pullback h).obj M) ((Scheme.Modules.pullback h).obj M') := by
  intro s'
  obtain ⟨U, hs, ⟨e⟩⟩ := hM (φ.base s')
  refine ⟨φ ⁻¹ᵁ U, hs, ⟨?_⟩⟩

  have hle : g' ⁻¹ᵁ (φ ⁻¹ᵁ U) ≤ h ⁻¹ᵁ (g ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, comm]
  let r : (g' ⁻¹ᵁ (φ ⁻¹ᵁ U)).toScheme ⟶ (g ⁻¹ᵁ U).toScheme := h.resLE (g ⁻¹ᵁ U) (g' ⁻¹ᵁ (φ ⁻¹ᵁ U)) hle
  have hr : r ≫ (g ⁻¹ᵁ U).ι = (g' ⁻¹ᵁ (φ ⁻¹ᵁ U)).ι ≫ h := Scheme.Hom.resLE_comp_ι _ _
  exact ((Scheme.Modules.pullbackComp (g' ⁻¹ᵁ (φ ⁻¹ᵁ U)).ι h).app M) ≪≫
    (Scheme.Modules.pullbackCongr hr.symm).app M ≪≫
      ((Scheme.Modules.pullbackComp r (g ⁻¹ᵁ U).ι).app M).symm ≪≫
        (Scheme.Modules.pullback r).mapIso e ≪≫
          (Scheme.Modules.pullbackComp r (g ⁻¹ᵁ U).ι).app M' ≪≫
            (Scheme.Modules.pullbackCongr hr).app M' ≪≫
              ((Scheme.Modules.pullbackComp (g' ⁻¹ᵁ (φ ⁻¹ᵁ U)).ι h).app M').symm
end S_AlgebraicGeometry_Polarisation_LocIsoOnBase_pullback_of_comp_eq
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Polarisation

universe u

theorem AlgebraicGeometry.Polarisation.LocIsoOnBase.pullback_of_comp_eq
    {S S' : Type u} [CommRing S] [CommRing S'] {X Y : Scheme.{u}}
    {g : X ⟶ Spec (CommRingCat.of S)} (g' : Y ⟶ Spec (CommRingCat.of S')) (h : Y ⟶ X)
    (φ : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (comm : h ≫ g = g' ≫ φ)
    {M M' : X.Modules} (hM : LocIsoOnBase g M M') :
    LocIsoOnBase g' ((Scheme.Modules.pullback h).obj M) ((Scheme.Modules.pullback h).obj M') := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_LocIsoOnBase_pullback_of_comp_eq.solution
end
