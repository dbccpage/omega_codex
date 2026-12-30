import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.GroupsHermitianForms
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates

open Complex RamanujanSelberg Matrix
open scoped Classical

namespace GeneralLinearForms.Proofs₂.PositivePartCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalMaassForms

theorem main : GeneralLinearForms.GodementJacquet.CapelliAsIteratedDerivatives → St_pos → PositiveDetKeepsInfinitesimalChar := by
  intro hc hp n φ l ⟨h1, h2, h3⟩
  obtain ⟨hw, hs⟩ := hp n φ
  refine ⟨h1, hs h2, fun u g => ?_⟩
  obtain ⟨s, c, hsc⟩ := hc n u
  rw [hsc _ (hs h2) g]
  have h4 := h3 u g
  rw [hsc _ h2 g] at h4
  simp only [hw, pl]
  split_ifs with hd
  · exact h4
  · simp

end GeneralLinearForms.Proofs₂.PositivePartCharacter
