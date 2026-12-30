import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.Truncations.CoefficientContinuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightJets.Truncations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.ActionProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesAction

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.Js
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Js AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Stmt MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC]

theorem actV_mem_tateAlgebraEqualRadius {h R : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (m : ℕ)
    (σ : padicInertiaSubgroup p) (v : Fin R → padicComplexPowerSeries p h) (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p m)) (i : Fin R) :
    semilinearVectorAction₂ p act U σ v i ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p m) := by
  have hrad : torsionPointRadius p m ∈ admissibleNormRadii ℂ_[p] p := rho_mem_admissibleNormRadii₂ m
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hrad
  have hY : isSubstAction (semilinearSeriesAction₂ p act) (fun σ => Matrix.of (openActionMatrixEntry p act σ)) := fun _ _ => rfl
  obtain ⟨cc, hcc⟩ : ∃ cc : ℂ_[p], ‖cc‖ = torsionPointRadius p m := hrad.2.2
  rw [← hcc] at hv hr0 hr1 ⊢
  exact cocycleTwistedAction_mem_tateAlgebraEqualRadius (semilinearSeriesAction₂ p act) hY hr0 hr1 U σ v hv i

theorem action_onS_eq_onS_actV {d e R : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} (hHT : openActionHodgeTateData p d e act c up)
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))) (io : ℂ_[p] →+* CC) (θ : Fin (d + 1) → CC)
    (σ : CC →+* CC) (u : padicInertiaSubgroup p) (hu : u ∈ act.G) (hσ : ∀ a, σ (io a) = io (u • a)) (hθ : ∀ j, σ (θ j) = θ j)
    (v : Fin R → padicComplexPowerSeries p (d + 1 + e)) :
    semilinearMatrixAction₃ (fun r l => onZ io (beta p io θ c) (U u r l)) σ (io (chi p (u : padicAbsGaloisGroup p)))
      (fun r => onS io (beta p io θ c) (v r)) = fun r => onS io (beta p io θ c) (semilinearVectorAction₂ p act U u v r) := by
  have hA : ∀ l, rescaleMapHom σ (io (chi p (u : padicAbsGaloisGroup p))) (onS io (beta p io θ c) (v l)) =
      onS io (beta p io θ c) (semilinearSeriesAction₂ p act u (v l)) :=
    fun l => AbsoluteGrothendieck.W71.Pn.restriction_to_sigma_equivariant (p := p) d e act c up hHT CC io θ σ u hu hσ hθ (v l)
  funext r
  simp only [semilinearMatrixAction₃, semilinearVectorAction₂, Matrix.mulVec, dotProduct, cocycleOverPadicComplex, Matrix.map_apply, hA, onZ, rankOneBaseCp_iota_eq_zc]
  simp only [← restrictionToSigmaHom_apply, map_sum, map_mul]

theorem theta_onS_eq_onS_add_mulVec {d e R : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} (hHT : openActionHodgeTateData p d e act c up)
    {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up t u)
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (io : ℂ_[p] →+* CC) (θ : Fin (d + 1) → CC)
    (v : Fin R → padicComplexPowerSeries p (d + 1 + e)) :
    ThetaConnection (T.map (onS io (beta p io θ c))) (fun r => onS io (beta p io θ c) (v r)) =
      fun r => onS io (beta p io θ c) (senDerivation₂ p d e c t (v r) + T.mulVec v r) := by
  funext r
  simp only [ThetaConnection, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [← onS_E hHT hL io θ (v r)]
  simp only [← restrictionToSigmaHom_apply, map_add, map_sum, map_mul]

theorem truncation_onS_eq_add_smul_difference_quotient {h R : ℕ} (k : ℕ) (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (a : ℂ_[p]) (ha : a ≠ 0)
    (v Av W : Fin R → padicComplexPowerSeries p h) :
    vectorJetTruncation k (fun r => onS io β (Av r)) = vectorJetTruncation k (fun r => onS io β (v r)) +
      io a • (vectorJetTruncation k (fun r => onS io β (C a⁻¹ * (Av r - v r) - W r)) + vectorJetTruncation k (fun r => onS io β (W r))) := by
  have e1 : (fun r => onS io β (Av r)) = (fun r => onS io β (v r)) +
      io a • ((fun r => onS io β (C a⁻¹ * (Av r - v r) - W r)) + fun r => onS io β (W r)) := by
    funext r
    have e0 : Av r = v r + C a * (C a⁻¹ * (Av r - v r) - W r + W r) := by
      rw [sub_add_cancel, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, add_sub_cancel]
    simp only [Pi.add_apply, Pi.smul_apply, PowerSeries.smul_eq_C_mul]
    conv_lhs => rw [e0]
    simp only [← restrictionToSigmaHom_apply, map_add, map_mul, map_sub]
    rw [restrictionToSigmaHom_apply io β (C a), onS_C]
  rw [e1, map_add, map_smul, map_add]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.Js
