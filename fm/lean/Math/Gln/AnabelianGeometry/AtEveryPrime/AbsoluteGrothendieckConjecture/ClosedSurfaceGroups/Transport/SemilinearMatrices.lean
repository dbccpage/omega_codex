import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Transport.SemilinearMatrices
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.TwistedJets

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Tr
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js MvPowerSeries Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem span_twisted_weight_one_and_high_order_stable_atEveryPrime (hp3 : 2 ≤ p) {d e R n : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))}
    {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))} (hB : Bare p d e R act c up U T)
    {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up t u) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (W : Fin n → Fin R → padicIntMvPowerSeries p (d + 1 + e)) (y : Fin n → padicInertiaSubgroup p → Fin (d + 1 + e) → ℤ_[p])
    (a : Fin n → Fin (d + 1) → ℂ_[p])
    (h4 : ∀ f, ∀ σ ∈ H, auxiliaryActionDatum p act U σ (W f) = (C (inertiaCyclotomicCharVal p σ) * th p (y f σ)) • W f ∧
      ∀ j, c j (toV p (y f σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • a f j - a f j) (k : ℕ) :
    (∀ σ ∈ H, ∀ x ∈ tr_Z W k, semilinearVectorAction₂ p act U σ x ∈ tr_Z W k) ∧ ∀ x ∈ tr_Z W k, senThetaOperator c t T x ∈ tr_Z W k := by
  have hV : ∀ f, ∀ σ ∈ H, semilinearVectorAction₂ p act U σ (fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (W f r)) =
      (C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ (1 : ℤ)) * MvPowerSeries.map (rankOneBaseCp p).ι (th p (y f σ))) •
        fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (W f r) := fun f σ hσ => by
    rw [vectorAction_map_coefficients, (h4 f σ hσ).1]
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_C, zpow_one, rankOneBaseCp_iota_eq_zc]
  refine ⟨fun σ hσ x hx => ?_, fun x hx => ?_⟩
  · refine tr_Z_stab W k (AddMonoidHom.ofMapSub (semilinearVectorAction₂ p act U σ) fun a b => (actV_sub act U σ a b).symm)
      (fun g f => ⟨_, (vectorAction_smul act U σ g _).trans (by rw [hV f σ hσ, smul_smul])⟩)
      (fun x hx r => Z_actV k act U σ x hx r) hx
  · refine tr_Z_stab W k (senThetaOperator c t T).toAddMonoidHom
      (fun g f => ⟨senDerivation₂ p d e c t g + g * (C ((1 : ℤ) : ℂ_[p]) + ∑ j, C (a f j) * t j), ?_⟩)
      (fun x hx r => mvSeriesVanishesToOrder_add k _ _ (mvSeriesVanishesToOrder_senDerivation hB.1 hL k _ (hx r)) (Z_mulVec k T x hx r)) hx
    funext r
    have h5 : senThetaOperator c t T (fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (W f r)) r =
        (C ((1 : ℤ) : ℂ_[p]) + ∑ j, C (a f j) * t j) * MvPowerSeries.map (GaussFieldAbelConverse.zc p) (W f r) :=
      MvPowerSeries.ext fun I => Z_coeff_eq (multiIndexTotalDegree I) (theta_eigenvalue_on_twisted_jets_atEveryPrime hp3 hB hL (multiIndexTotalDegree I) hH (y f) (a f)
        (fun σ hσ => (h4 f σ hσ).2) 1 _ (fun σ hσ => by rw [hV f σ hσ, sub_self]; exact Submodule.zero_mem _) r)
        le_rfl
    show senThetaOperator c t T _ r = _
    rw [senThetaOperator_smul, h5, Pi.smul_apply, smul_eq_mul]
    ring

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Tr
