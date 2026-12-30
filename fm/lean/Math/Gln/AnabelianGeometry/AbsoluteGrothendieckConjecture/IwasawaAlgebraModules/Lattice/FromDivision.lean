import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.Lattice.Saturation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.Lattice.Continuity

namespace AbsoluteGrothendieck.IwasawaAlgebraModules.JetLattice₂
open MvPowerSeries AbsoluteGrothendieck.MultivariableSenOperator.Stmt
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem lat_main_of (hD : PowerSeriesDivisionStep p) : LatticeCoordinatesExist p := by
  intro h n j
  have := lat_fin p hD h n j
  have := isTorsionFree_quotient_omegaIdealPowSaturation p h n j
  obtain ⟨m, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ_[p])
    (M := padicIntMvPowerSeries p h ⧸ omegaIdealPowSaturation p h n j)
  refine ⟨m, b.equivFun.toLinearMap ∘ₗ (omegaIdealPowSaturation p h n j).mkQ, ?_, ?_, ?_⟩
  · exact b.equivFun.surjective.comp (Submodule.mkQ_surjective _)
  · intro f
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact Iff.rfl
  · refine lat_cont p (n := n) (j := j) _ fun f hf => ?_
    rw [LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2 ((lat_mem_S p).2 ⟨0, by rw [pow_zero, one_smul]; exact hf⟩),
      map_zero]

end
end AbsoluteGrothendieck.IwasawaAlgebraModules.JetLattice₂
