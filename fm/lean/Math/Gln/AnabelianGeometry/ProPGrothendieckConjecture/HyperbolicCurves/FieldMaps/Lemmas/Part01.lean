import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.CommonKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.AlgebraicClosureDescent

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem axSenTateInvariants_holds : AxSenTateInvariants := by
  intro p _ U b h
  obtain ⟨E, fE, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (U.isOpen.mem_nhds U.one_mem)
  let f : E →ₗ[ℚ_[p]] ℂ_[p] := (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).toLinearMap.comp E.val.toLinearMap
  have c : IsClosed (f.range : Set ℂ_[p]) := f.range.closed_of_finiteDimensional
  have m : b ∈ (f.range : Set ℂ_[p]) := c.closure_subset (Metric.mem_closure_iff.2 fun ε e => by
    obtain ⟨y, hy, n⟩ := ProPGrothendieck.SenTheoryCharts.exists_algebraic_approx_fixed_by_stabilizer b ε e
    have k : y ∈ E := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup E]
      exact fun σ => hy σ (h σ (hE σ.2))
    exact ⟨y, ⟨⟨y, k⟩, rfl⟩, by rwa [dist_eq_norm]⟩)
  obtain ⟨a, rfl⟩ := m
  exact ⟨a, rfl⟩
end ProPGrothendieck.HyperbolicCurves
