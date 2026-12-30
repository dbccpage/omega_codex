import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantMapCount.DataStatements
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeSpan.KernelCriterion
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeSpan.IndependenceTransfer
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

set_option synthInstance.maxHeartbeats 400000 in
theorem latticeSpanData_of_parts (hU4 : U4) (hU5 : U5) (hN1 : N1) (hK1 : K1) (hY0 : Y0) (hU0 : U0) (hD2 : D2) : EquivariantCountFirstDataStatement := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR V0 hV0 io0 g0 hio0 hg0
  obtain ⟨s', -, hLs, hfg⟩ := comp_io0_eq_zero_iff hU4 hU5 hN1 hK1 hY0 hU0 hD2 l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g
    hG hS hR V0 hV0 io0 hio0
  have hLe : ∀ j ∈ InducedHomLattice X E, j ∘ₗ (s' - 1) ∈ InducedHomLattice X E := fun j hj => by
    simp only [LinearMap.comp_sub, Module.End.one_eq_id, LinearMap.comp_id]
    exact sub_mem (hLs j hj) hj
  let fI : (S.Z →ₗ[ℚ_[l]] E.toSv.Z) →ₗ[ℚ_[l]] (V0 →ₗ[ℚ_[l]] E.toSv.Z) := LinearMap.lcomp ℚ_[l] E.toSv.Z io0
  let gE : (S.Z →ₗ[ℚ_[l]] E.toSv.Z) →ₗ[ℚ_[l]] (S.Z →ₗ[ℚ_[l]] E.toSv.Z) := LinearMap.lcomp ℚ_[l] E.toSv.Z (s' - 1)
  have hfI : ∀ j, fI j = j ∘ₗ io0 := fun j => LinearMap.ext fun _ => rfl
  have hgE : ∀ j, gE j = j ∘ₗ (s' - 1) := fun j => LinearMap.ext fun _ => rfl
  obtain ⟨nb, u, u', NB, hBl⟩ := hG.2.2.2.2
  obtain ⟨_x, _y, _e, _J, _J', -, -, hIdLa, -⟩ := hU4 l f r k ρ R Ω κ F B P b a ε E Y M τ S X nb u u' NB hBl
  have hT := linearIndependence_image_of_ker_eq_on_span (InducedHomLattice X E) fI gE hIdLa (fun j hj => by rw [hgE]; exact hLe j hj)
    (fun j hj => by rw [hfI, hgE]; exact hfg j hj)
  simp only [hfI] at hT
  exact hT

end PadicSections.G.LocalCurveModels
