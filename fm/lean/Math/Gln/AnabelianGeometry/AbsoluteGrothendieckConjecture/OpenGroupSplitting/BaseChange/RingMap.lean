import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenBaseChangeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmAction

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h h' : ℕ}

theorem ps_ι_eq (x : ℤ_[p]) : (rankOneBaseCp p).ι x = algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p]) := rfl

theorem ps_smul_ι (σ : padicAbsGaloisGroup p) (x : ℤ_[p]) : σ • (rankOneBaseCp p).ι x = (rankOneBaseCp p).ι x := by
  rw [ps_ι_eq, padicAbsGalois_smul_algebraMap]

def ps_phi (M : Fin h → Fin h' → ℤ_[p]) (i : Fin h) : padicComplexPowerSeries p h' :=
  MvPowerSeries.map (rankOneBaseCp p).ι (th p (M i) - 1)

theorem ps_phi_const (M : Fin h → Fin h' → ℤ_[p]) (i : Fin h) : constantCoeff (ps_phi M i) = 0 := by
  rw [ps_phi, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    map_sub, map_one, th, map_prod]
  simp [AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.constantCoeff_padicBinomialPow_eq_one]

theorem ps_hs (M : Fin h → Fin h' → ℤ_[p]) : HasSubst (ps_phi (p := p) M) :=
  hasSubst_of_constantCoeff_zero (ps_phi_const M)

def ps_R (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h' → ℤ_[p]) : padicComplexPowerSeries p h →+* padicComplexPowerSeries p h' :=
  (substAlgHom (ps_hs M)).toRingHom.comp
    (MvPowerSeries.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ0))

theorem ps_R_eq (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h' → ℤ_[p]) (f : padicComplexPowerSeries p h) :
    twistedSubstitutionCp p σ0 M f = ps_R σ0 M f := by
  rw [ps_R, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
  rfl

theorem ps_R_C (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h' → ℤ_[p]) (a : ℂ_[p]) :
    ps_R σ0 M (C a) = C (σ0 • a) := by
  rw [ps_R, RingHom.comp_apply, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coe_substAlgHom, subst_C]
  rfl

theorem ps_R_X (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h' → ℤ_[p]) (i : Fin h) :
    ps_R σ0 M (X i) = ps_phi M i := by
  rw [ps_R, RingHom.comp_apply, map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coe_substAlgHom, subst_X (ps_hs M)]

theorem ps_th_phi (M : Fin h → Fin h' → ℤ_[p]) (i : Fin h) (m : Fin h') :
    (1 + X m) * pderiv (R := ℂ_[p]) m (ps_phi M i) =
      C ((rankOneBaseCp p).ι (M i m)) * (1 + ps_phi M i) := by
  have h1 := congrArg (MvPowerSeries.map (rankOneBaseCp p).ι)
    (AbsoluteGrothendieck.PolydiscTaylorSeries.Gd.log_dprod (p := p) (M i) m)
  rw [map_mul, map_mul, map_add, map_one, map_X, map_C, ← pderiv_map_padicInt_series] at h1
  have h2 : 1 + ps_phi M i = MvPowerSeries.map (rankOneBaseCp p).ι (th p (M i)) := by
    rw [ps_phi, map_sub, map_one]
    ring
  have h3 : pderiv (R := ℂ_[p]) m (ps_phi M i) =
      pderiv (R := ℂ_[p]) m (MvPowerSeries.map (rankOneBaseCp p).ι (th p (M i))) := by
    rw [← h2, map_add, Derivation.map_one_eq_zero, zero_add]
  rw [h3, h2]
  exact h1

theorem ps_map_log (σ0 : padicAbsGaloisGroup p) (i : Fin h) :
    MvPowerSeries.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ0) (logOneAddX₂ p i) =
      logOneAddX₂ p i := by
  ext I
  rw [coeff_map]
  show MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ0 (logOneAddX₂ p i I) = logOneAddX₂ p i I
  unfold logOneAddX₂
  split_ifs <;> simp [map_div₀]

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
