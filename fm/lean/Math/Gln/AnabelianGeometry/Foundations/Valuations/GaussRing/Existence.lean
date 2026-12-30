import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRing.ResidueMap
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRing.ResidueMapStatement
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRing.ResidueMapExtension

noncomputable section

namespace PadicSections
namespace G
namespace GaussRingResidueMap

open Polynomial

variable {F : Type} [Field F] (u : ValuationSubring F)

theorem rho_max (x : GaussValuationRing u) (hx : x ∈ IsLocalRing.maximalIdeal (GaussValuationRing u)) : rho u x = 0 := by
  by_contra hne
  apply hx
  obtain ⟨f, g, h⟩ := (mem_gaussValuationRing_iff_exists_rep u).1 x.2
  rw [rho_rep u h] at hne
  have hf : phi u f ≠ 0 := by
    intro h0; apply hne; unfold val; rw [h0, map_zero, zero_div]
  have hif : iA u f ≠ 0 := ne_zero_of_phi u hf
  have hx0 : (x : RatFunc F) ≠ 0 := by
    intro h0; apply hif; rw [← h.2, h0, zero_mul]
  have hinv : Rep u (x : RatFunc F)⁻¹ g f := ⟨hf, by rw [← h.2]; field_simp⟩
  exact isUnit_iff_exists_inv.mpr ⟨⟨_, mem_of_rep u hinv⟩, Subtype.ext (by
    show (x : RatFunc F) * (x : RatFunc F)⁻¹ = (1 : RatFunc F); exact mul_inv_cancel₀ hx0)⟩

theorem rho_C (c : F) (hc : c ∈ u) (h : algebraMap F (RatFunc F) c ∈ GaussValuationRing u) :
    rho u ⟨_, h⟩ = algebraMap _ (RatFunc (IsLocalRing.ResidueField u)) (IsLocalRing.residue u ⟨c, hc⟩) := by
  have hr : Rep u (algebraMap F (RatFunc F) c) (C ⟨c, hc⟩) 1 := by
    have := rep_of u (C ⟨c, hc⟩); rwa [iA_C_eq_algebraMap] at this
  rw [rho_rep u (x := ⟨_, h⟩) hr]
  simp [val, phi, RatFunc.algebraMap_C]

theorem rho_X (h : (RatFunc.X : RatFunc F) ∈ GaussValuationRing u) : rho u ⟨_, h⟩ = RatFunc.X := by
  have hr : Rep u (RatFunc.X : RatFunc F) X 1 := by
    have := rep_of u X; rwa [iA_eq_algebraMap_map_subtype, Polynomial.map_X, RatFunc.algebraMap_X] at this
  rw [rho_rep u (x := ⟨_, h⟩) hr]
  simp [val, phi, RatFunc.algebraMap_X]

end GaussRingResidueMap

theorem existsGaussRingWithResidueMap_holds : ExistsGaussRingWithResidueMap := fun _ _ u =>
  ⟨GaussRingResidueMap.GaussValuationRing u, GaussRingResidueMap.rho u, GaussRingResidueMap.gauss u, GaussRingResidueMap.rho_max u, GaussRingResidueMap.rho_C u,
    GaussRingResidueMap.rho_X u⟩

theorem existsGaussData_holds : ExistsGaussData := existsGaussData_of existsGaussRingWithResidueMap_holds residueMapExtendsToClosedField_holds

end G
end PadicSections
