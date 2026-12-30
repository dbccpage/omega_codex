import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.JetMap.Defs
namespace AbsoluteGrothendieck.IwasawaAlgebraModules.JetMap₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.IwasawaAlgebraModules
  MvPowerSeries Matrix Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem coordinates_single_eq_single {h R m : ℕ} (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) (s : Fin m → padicIntMvPowerSeries p h)
    (hs : ∀ a, π (s a) = Pi.single a 1) (q : Fin R × Fin m) :
    pc p π (Pi.single q.1 (s q.2)) = Pi.single q 1 := by
  funext q'
  obtain ⟨r, a⟩ := q
  obtain ⟨r', a'⟩ := q'
  simp only [pc]
  by_cases hr : r' = r
  · subst hr
    rw [Pi.single_eq_same, hs]
    by_cases ha : a' = a
    · subst ha; simp
    · rw [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne (by simp [ha])]
  · rw [Pi.single_eq_of_ne hr, map_zero, Pi.single_eq_of_ne (by simp [hr])]
    rfl

theorem end_coord_sub {h R m : ℕ} (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) (s : Fin m → padicIntMvPowerSeries p h)
    (hs : ∀ a, π (s a) = Pi.single a 1) (x : Fin R → padicIntMvPowerSeries p h) (r : Fin R) :
    π ((x - ∑ q, pc p π x q • (Pi.single q.1 (s q.2) : Fin R → padicIntMvPowerSeries p h)) r) = 0 := by
  funext b
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, map_sub, map_sum, map_smul,
    Pi.zero_apply]
  rw [Fintype.sum_prod_type]
  simp only [Pi.single_apply, smul_ite, smul_zero, apply_ite π, map_zero, Finset.sum_apply,
    Pi.smul_apply, ite_apply, Pi.zero_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true, hs]
  simp [pc, Pi.single_apply]
end
end AbsoluteGrothendieck.IwasawaAlgebraModules.JetMap₂
