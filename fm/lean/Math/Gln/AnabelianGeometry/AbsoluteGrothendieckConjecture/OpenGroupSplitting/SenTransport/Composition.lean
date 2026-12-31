import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenTransport.Substitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.ActionMatrixContinuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ActionMatrixDefs
namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃ AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {a b c : ℕ}

theorem binomialSubstRingHom_binomialMonomial (M1 : Fin b → Fin c → ℤ_[p]) (v : Fin b → ℤ_[p]) :
    binomialSubstRingHom M1 (th p v) = th p (∑ k, v k • M1 k) := by
  rw [th, map_prod, binomialMonomial_sum]
  exact Finset.prod_congr rfl fun k _ => substitution_onePlusXPow_eq_th_smul M1 k (v k)

theorem S_subst (M1 : Fin b → Fin c → ℤ_[p]) (M2 : Fin a → Fin b → ℤ_[p]) (i : Fin a) :
    subst (transportSubstSeries M1) (transportSubstSeries M2 i) = transportSubstSeries (fun i => ∑ k, M2 i k • M1 k) i := by
  have e : transportSubstSeries M1 = fun j => MvPowerSeries.map (rankOneBaseCp p).ι (binomialSubstSeries M1 j) := rfl
  rw [e, show transportSubstSeries M2 i = MvPowerSeries.map (rankOneBaseCp p).ι (th p (M2 i) - 1) from rfl,
    ← map_subst (T_hasSubst M1), ← binomialSubstRingHom_apply, map_sub, map_one, binomialSubstRingHom_binomialMonomial]
  rfl

theorem pshC_eq (σ : padicAbsGaloisGroup p) (M : Fin a → Fin b → ℤ_[p]) (f : padicComplexPowerSeries p a) :
    twistedSubstitutionCp p σ M f = subst (transportSubstSeries M) (MvPowerSeries.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ) f) :=
  rfl

theorem semilinear_pushforward_comp (σ1 σ2 : padicAbsGaloisGroup p) (M1 : Fin b → Fin c → ℤ_[p]) (M2 : Fin a → Fin b → ℤ_[p])
    (f : padicComplexPowerSeries p a) :
    twistedSubstitutionCp p σ1 M1 (twistedSubstitutionCp p σ2 M2 f) = twistedSubstitutionCp p (σ1 * σ2) (fun i => ∑ k, M2 i k • M1 k) f := by
  have e1 : (fun i => MvPowerSeries.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ1) (transportSubstSeries M2 i)) =
      transportSubstSeries M2 := by
    funext i
    ext I
    rw [coeff_map, transportSubstSeries, coeff_map]
    exact iota_fix σ1 _
  have e2 : MvPowerSeries.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ1)
      (MvPowerSeries.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ2) f) =
      MvPowerSeries.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (σ1 * σ2)) f := by
    ext I
    simp only [coeff_map, MulSemiringAction.toRingHom_apply, mul_smul]
  rw [pshC_eq, pshC_eq, map_subst (hasSubst_transportSubstSeries M2), e1,
    subst_comp_subst_apply (hasSubst_transportSubstSeries M2) (hasSubst_transportSubstSeries M1), pshC_eq, e2]
  congr 1
  funext i
  exact S_subst M1 M2 i

theorem actA_eq (act : OpenInertiaAction p a) (τ : padicInertiaSubgroup p) (f : padicComplexPowerSeries p a) :
    semilinearSeriesAction₂ p act τ f = twistedSubstitutionCp p (τ : padicAbsGaloisGroup p) (openActionMatrixEntry p act τ) f := rfl

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport
