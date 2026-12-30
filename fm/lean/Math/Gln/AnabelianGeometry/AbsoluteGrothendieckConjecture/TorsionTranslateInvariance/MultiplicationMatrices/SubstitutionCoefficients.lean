import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.MultiplicationMatrices.ExponentialBound

namespace AbsoluteGrothendieck.W72.Mult
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC] {p h : ℕ} [Fact p.Prime]

theorem hasSubst_exp_sub_one (β : (Fin h → ℤ_[p]) → CC) :
    MvPowerSeries.HasSubst (fun i : Fin h => es (β (Pi.single i 1)) - 1) := by
  refine ⟨fun s => ?_, fun d => Set.toFinite _⟩
  have : PowerSeries.constantCoeff (es (β (Pi.single s 1)) - 1) = 0 := by
    rw [map_sub, exponentialBound_constantCoeff_es, map_one, sub_self]
  exact this ▸ IsNilpotent.zero

theorem coeff_restriction_eq_tsum (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (f : padicComplexPowerSeries p h) (k : ℕ) :
    Summable (fun I : Fin h →₀ ℕ => io (MvPowerSeries.coeff I f) *
        PowerSeries.coeff k (∏ i, (es (β (Pi.single i 1)) - 1) ^ (I i))) ∧
      PowerSeries.coeff k (onS io β f) = ∑' I : Fin h →₀ ℕ, io (MvPowerSeries.coeff I f) *
        PowerSeries.coeff k (∏ i, (es (β (Pi.single i 1)) - 1) ^ (I i)) := by
  have hfin := MvPowerSeries.coeff_subst_finite (hasSubst_exp_sub_one β) (MvPowerSeries.map io f) (Finsupp.single () k)
  have e : (fun d : Fin h →₀ ℕ => MvPowerSeries.coeff d (MvPowerSeries.map io f) •
      MvPowerSeries.coeff (Finsupp.single () k)
        (d.prod fun s e => (es (β (Pi.single s 1)) - 1) ^ e)) = fun I : Fin h →₀ ℕ =>
      io (MvPowerSeries.coeff I f) * PowerSeries.coeff k (∏ i, (es (β (Pi.single i 1)) - 1) ^ (I i)) := by
    funext I
    rw [MvPowerSeries.coeff_map, smul_eq_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    rfl
  rw [e] at hfin
  refine ⟨summable_of_hasFiniteSupport hfin, ?_⟩
  rw [tsum_eq_finsum hfin, ← e, ← MvPowerSeries.coeff_subst (hasSubst_exp_sub_one β)]
  rfl
end

end
end AbsoluteGrothendieck.W72.Mult
