import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.HeisenbergCoverOperators.SenMatrixSplitting

namespace AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem hasSubst_exp_sub_one₃ {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ} (β : (Fin h → ℤ_[p]) → CC) :
    MvPowerSeries.HasSubst (fun i : Fin h => (es (β (Pi.single i 1)) - 1 : PowerSeries CC)) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => constantCoeff_expSeries_sub_one _

def restrictionSigmaHom {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ} (io : ℂ_[p] →+* CC)
    (β : (Fin h → ℤ_[p]) → CC) : padicComplexPowerSeries p h →+* PowerSeries CC :=
  (MvPowerSeries.substAlgHom (hasSubst_exp_sub_one₃ β)).toRingHom.comp (MvPowerSeries.map io)

theorem restrictionSigmaHom_apply {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ} (io : ℂ_[p] →+* CC)
    (β : (Fin h → ℤ_[p]) → CC) (f : padicComplexPowerSeries p h) : restrictionSigmaHom io β f = onS io β f := by
  show (MvPowerSeries.substAlgHom (hasSubst_exp_sub_one₃ β)) (MvPowerSeries.map io f) = _
  rw [MvPowerSeries.coe_substAlgHom]
  rfl

def translateRestrictionHom {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ} (hSh : TorsionTranslationRingHom p)
    (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (ζ : Fin h → ℂ_[p]) (hζ : IsPrimePowerTorsionPoint p ζ) :
    padicIntMvPowerSeries p h →+* PowerSeries CC where
  toFun f := res p io β ζ (iA p f)
  map_one' := by
    have h1 : iA p (1 : padicIntMvPowerSeries p h) = MvPowerSeries.C 1 := by simp [iA]
    rw [h1, res, ((hSh h).2.2.2.2.2 ζ hζ).2.2.1, ← restrictionSigmaHom_apply, map_one, map_one]
  map_mul' f g := by
    have hm : iA p (f * g) = iA p f * iA p g := by simp [iA]
    rw [hm, res, (((hSh h).2.2.2.2.2 ζ hζ).2.1 _ _ ((hSh h).1 f) ((hSh h).1 g)).2, ← restrictionSigmaHom_apply, map_mul,
      restrictionSigmaHom_apply, restrictionSigmaHom_apply]
    rfl
  map_zero' := by
    have h0 : iA p (0 : padicIntMvPowerSeries p h) = MvPowerSeries.C 0 := by simp [iA]
    rw [h0, res, ((hSh h).2.2.2.2.2 ζ hζ).2.2.1, ← restrictionSigmaHom_apply, map_zero, map_zero]
  map_add' f g := by
    have hm : iA p (f + g) = iA p f + iA p g := by simp [iA]
    rw [hm, res, (((hSh h).2.2.2.2.2 ζ hζ).2.1 _ _ ((hSh h).1 f) ((hSh h).1 g)).1, ← restrictionSigmaHom_apply, map_add,
      restrictionSigmaHom_apply, restrictionSigmaHom_apply]
    rfl

theorem translateRestrictionHom_apply {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ} (hSh : TorsionTranslationRingHom p)
    (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (ζ : Fin h → ℂ_[p]) (hζ : IsPrimePowerTorsionPoint p ζ) (f : padicIntMvPowerSeries p h) :
    translateRestrictionHom hSh io β ζ hζ f = res p io β ζ (iA p f) := rfl

end
end AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂
