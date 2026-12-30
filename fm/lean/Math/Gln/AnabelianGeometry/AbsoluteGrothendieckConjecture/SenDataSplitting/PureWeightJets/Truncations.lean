import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightJets.RestrictionSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.RestrictionEquivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.RankAdditivity

namespace AbsoluteGrothendieck.W71.Js
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC]

theorem truncation_onS_eq_smul {h R k : ℕ} (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (v g : Fin R → padicComplexPowerSeries p h)
    (a : ℂ_[p]) (hv : ∀ r, mvSeriesVanishesToOrder k (g r - C a * v r)) :
    vectorJetTruncation k (fun r => onS io β (g r)) = io a • vectorJetTruncation k (fun r => onS io β (v r)) := by
  rw [← map_smul]
  refine vectorJetTruncation_eq_of_seriesVanishesToOrder fun r => ?_
  simp only [Pi.smul_apply]
  rw [PowerSeries.smul_eq_C_mul, ← onS_C io β a, ← onS_mul₂, onS_sub]
  exact onS_Z io β (hv r)

theorem Th_eig {d e R k : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} (hHT : openActionHodgeTateData p d e act c up)
    {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} (hL : isLogHodgeTateDecomposition p d e c up t u)
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (io : ℂ_[p] →+* CC) (θ : Fin (d + 1) → CC)
    (v : Fin R → padicComplexPowerSeries p (d + 1 + e)) (a : ℂ_[p])
    (hv : ∀ r, mvSeriesVanishesToOrder k (senDerivation₂ p d e c t (v r) + T.mulVec v r - C a * v r)) :
    vectorJetTruncation k (ThetaConnection (T.map (onS io (beta p io θ c))) (fun r => onS io (beta p io θ c) (v r))) =
      io a • vectorJetTruncation k (fun r => onS io (beta p io θ c) (v r)) := by
  have e1 : ThetaConnection (T.map (onS io (beta p io θ c))) (fun r => onS io (beta p io θ c) (v r)) =
      fun r => onS io (beta p io θ c) (senDerivation₂ p d e c t (v r) + T.mulVec v r) := by
    funext r
    simp only [ThetaConnection, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [← onS_E hHT hL io θ (v r)]
    simp only [← restrictionToSigmaHom_apply, map_add, map_sum, map_mul]
  rw [e1]
  exact truncation_onS_eq_smul io _ v _ a hv

theorem Phi_eig {d e R k : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} (hHT : openActionHodgeTateData p d e act c up)
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))) (io : ℂ_[p] →+* CC) (θ : Fin (d + 1) → CC)
    (σ : CC →+* CC) (u : padicInertiaSubgroup p) (hu : u ∈ act.G) (hσ : ∀ a, σ (io a) = io (u • a)) (hθ : ∀ j, σ (θ j) = θ j)
    (v : Fin R → padicComplexPowerSeries p (d + 1 + e)) (a : ℂ_[p]) (hv : ∀ r, mvSeriesVanishesToOrder k (semilinearVectorAction₂ p act U u v r - C a * v r)) :
    vectorJetTruncation k (semilinearMatrixAction₃ (fun r l => onZ io (beta p io θ c) (U u r l)) σ (io (chi p (u : padicAbsGaloisGroup p)))
      (fun r => onS io (beta p io θ c) (v r))) = io a • vectorJetTruncation k (fun r => onS io (beta p io θ c) (v r)) := by
  have hA : ∀ l, rescaleMapHom σ (io (chi p (u : padicAbsGaloisGroup p))) (onS io (beta p io θ c) (v l)) =
      onS io (beta p io θ c) (semilinearSeriesAction₂ p act u (v l)) :=
    fun l => AbsoluteGrothendieck.W71.Pn.restriction_to_sigma_equivariant (p := p) d e act c up hHT CC io θ σ u hu hσ hθ (v l)
  have e1 : semilinearMatrixAction₃ (fun r l => onZ io (beta p io θ c) (U u r l)) σ (io (chi p (u : padicAbsGaloisGroup p)))
      (fun r => onS io (beta p io θ c) (v r)) = fun r => onS io (beta p io θ c) (semilinearVectorAction₂ p act U u v r) := by
    funext r
    simp only [semilinearMatrixAction₃, semilinearVectorAction₂, Matrix.mulVec, dotProduct, cocycleOverPadicComplex, Matrix.map_apply, hA, onZ, rankOneBaseCp_iota_eq_zc]
    simp only [← restrictionToSigmaHom_apply, map_sum, map_mul]
  rw [e1]
  exact truncation_onS_eq_smul io _ v _ a hv

end
end AbsoluteGrothendieck.W71.Js
