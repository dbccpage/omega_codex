import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EulerFactorisation

open Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.CrudeBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanConverse

theorem main : RankinSelbergIntegrals.SatakeParameterPowerBound → RankinSelbergIntegrals.St_herm → SatakeParameterCrudeBound := by
  intro hc hh n
  obtain ⟨c, h⟩ := hc n
  refine ⟨c, fun k _ _ f v a hn hS z hz => ⟨h k f v a hn hS z hz, ?_⟩⟩
  have hm : (conj z)⁻¹ ∈ a := by
    have := hh k f v a hS
    rw [← this]
    exact Multiset.mem_map.2 ⟨z, hz, rfl⟩
  have := h k f v a hn hS _ hm
  rwa [norm_inv, RCLike.norm_conj, ← norm_inv] at this

end GeneralLinearForms.Proofs₂.CrudeBound
