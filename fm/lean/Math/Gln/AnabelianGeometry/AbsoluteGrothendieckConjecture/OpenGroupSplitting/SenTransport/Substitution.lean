import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenBaseChangeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.RestrictedSubstitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.Substitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.TateBound
namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃ AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h h' : ℕ}

def transportSubstSeries (M : Fin h → Fin h' → ℤ_[p]) (i : Fin h) : padicComplexPowerSeries p h' :=
  MvPowerSeries.map (rankOneBaseCp p).ι (th p (M i) - 1)

theorem constantCoeff_transportSubstSeries (M : Fin h → Fin h' → ℤ_[p]) (i : Fin h) : constantCoeff (transportSubstSeries M i) = 0 := by
  rw [transportSubstSeries, constantCoeff_map, map_sub, constantCoeff_binomialMonomial, map_one, sub_self, map_zero]

theorem norm_coeff_transportSubstSeries_le_one (M : Fin h → Fin h' → ℤ_[p]) (i : Fin h) (I : Fin h' →₀ ℕ) :
    ‖coeff I (transportSubstSeries M i)‖ ≤ 1 := by
  rw [transportSubstSeries, coeff_map, AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm]
  exact PadicInt.norm_le_one _

theorem hasSubst_transportSubstSeries (M : Fin h → Fin h' → ℤ_[p]) : HasSubst (transportSubstSeries M) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_transportSubstSeries M)

theorem iota_fix (σ0 : padicAbsGaloisGroup p) (a : ℤ_[p]) : σ0 • (rankOneBaseCp p).ι a = (rankOneBaseCp p).ι a :=
  padicAbsGalois_smul_algebraMap σ0 (a : ℚ_[p])

def semilinearPushforwardRingHom (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h' → ℤ_[p]) : padicComplexPowerSeries p h →+* padicComplexPowerSeries p h' :=
  (substAlgHom (R := ℂ_[p]) (hasSubst_transportSubstSeries M)).toRingHom.comp
    (MvPowerSeries.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ0))

theorem semilinearPushforwardRingHom_apply (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h' → ℤ_[p]) (f : padicComplexPowerSeries p h) :
    semilinearPushforwardRingHom σ0 M f = twistedSubstitutionCp p σ0 M f := by
  show (substAlgHom (R := ℂ_[p]) (hasSubst_transportSubstSeries M)) _ = _
  rw [coe_substAlgHom]
  rfl

theorem semilinear_pushforward_C (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h' → ℤ_[p]) (a : ℂ_[p]) :
    twistedSubstitutionCp p σ0 M (C a) = C (σ0 • a) := by
  unfold twistedSubstitutionCp
  rw [map_C, subst_C]
  rfl

theorem th_gauss (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h' → ℤ_[p]) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    twistedSubstitutionCp p σ0 M f ∈ tateAlgebraEqualRadius ℂ_[p] h' r ∧
      polyradiusGaussNorm (fun _ : Fin h' => r) (twistedSubstitutionCp p σ0 M f) ≤ polyradiusGaussNorm (fun _ : Fin h => r) f := by
  obtain ⟨hm, hg⟩ := map_tate (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ0)
    (fun x => norm_padicAbsGalois_smul σ0 x) hf
  obtain ⟨hs, hsg⟩ := subst_tate (constantCoeff_transportSubstSeries M) (norm_coeff_transportSubstSeries_le_one M) hr0 hr1 hm
  exact ⟨hs, hsg.trans hg.le⟩

theorem semilinear_pushforward_map_iota (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h' → ℤ_[p]) (f : padicIntMvPowerSeries p h) :
    twistedSubstitutionCp p σ0 M (MvPowerSeries.map (rankOneBaseCp p).ι f) = MvPowerSeries.map (rankOneBaseCp p).ι (psh p M f) := by
  have e1 : MvPowerSeries.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ0)
      (MvPowerSeries.map (rankOneBaseCp p).ι f) = MvPowerSeries.map (rankOneBaseCp p).ι f := by
    ext I
    rw [coeff_map, coeff_map]
    exact iota_fix σ0 _
  unfold twistedSubstitutionCp psh
  rw [e1]
  exact (map_subst (T_hasSubst M) f).symm

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport
