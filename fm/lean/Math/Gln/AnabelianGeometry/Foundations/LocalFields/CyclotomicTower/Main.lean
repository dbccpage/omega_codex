import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicTower.PrimitiveRootNorm
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicTower.Degree
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicTower.CyclotomicCharacter
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicTower.PowerFixesField
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicTower.PrincipalUnitRoots
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicComplex.CyclotomicAction
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

theorem G1_holds : G1 := by
  intro l _
  refine ⟨fun N z hz => ⟨G1_A_norm N hz, (cyclotomic_norm_values_and_finrank N hz).1, (cyclotomic_norm_values_and_finrank N hz).2⟩,
    G1_H_onto, fun k => ?_⟩
  obtain ⟨D, hD, hDk⟩ := exists_pow_fixing_of_isometric k
  obtain ⟨N, hN⟩ := G1_J_root (l := l) hD
  refine ⟨N, fun σ _ hchi => ?_⟩
  set c := cyclotomicCharacter ℂ_[l] l σ with hcdef
  have hc : ‖(c : ℤ_[l]) - 1‖ ≤ ((l : ℝ) ^ N)⁻¹ := by
    rw [← norm_padicInt_coe_padicComplex, map_sub, map_one]; exact hchi
  obtain ⟨w, hw⟩ := hN _ hc
  have hwu : IsUnit w := (isUnit_pow_iff hD.ne').1 (by rw [hw]; exact c.isUnit)
  obtain ⟨ρ, hρ, hρc⟩ := G1_H_onto hwu.unit
  refine ⟨ρ ^ D, hDk ρ hρ, ?_⟩
  show chi (ρ ^ D) = zc (c : ℤ_[l])
  rw [cyclotomicChar_map_pow, hρc, IsUnit.unit_spec, ← map_pow, hw]

end PadicSections.G.SectionDatumSenTheory
