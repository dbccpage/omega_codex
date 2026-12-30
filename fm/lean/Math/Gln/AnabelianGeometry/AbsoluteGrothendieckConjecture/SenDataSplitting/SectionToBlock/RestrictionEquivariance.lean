import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.CoefficientAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MultiplicativeLeafAction

namespace AbsoluteGrothendieck.W71.Pn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem act_toV_single_eq_toV_matrix_row {d e : ℕ} (act : OpenInertiaAction p (d + 1 + e)) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (hHT : openActionHodgeTateData p d e act c up) (u : padicInertiaSubgroup p)
    (i : Fin (d + 1 + e)) :
    act u (toV p (Pi.single i 1)) = toV p (fun j => openActionMatrixEntry p act u i j) := by
  have hn : ∀ k, ‖(Pi.single i (1 : ℚ_[p]) : padicRationalSpace p (d + 1 + e)) k‖ ≤ 1 := by
    intro k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  have hm : ∀ j, ((openActionMatrixEntry p act u i j : ℤ_[p]) : ℚ_[p]) = act u (Pi.single i 1) j := fun j => by
    have hx := hHT.1 u _ hn j
    have e : openActionMatrixEntry p act u i j = ⟨act u (Pi.single i 1) j, hx⟩ := dif_pos hx
    rw [e]
  rw [AbsoluteGrothendieck.W71.Sn.toV_single_one₂]
  funext j
  simp only [toV]
  rw [hm j]

theorem restriction_to_sigma_equivariant : Act_Cut p := by
  intro d e act c up hHT CC _ _ io t σ u hu hσ ht f
  set β := beta p io t c with hβdef
  have hc : ∀ i, PowerSeries.constantCoeff (es (β (Pi.single i 1)) - 1) = 0 := fun i => by
    rw [map_sub, binomial_constantCoeff_es, map_one, sub_self]
  have hb : MvPowerSeries.HasSubst (fun i => es (β (Pi.single i 1)) - 1) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero hc
  have hlin := ((AbsoluteGrothendieck.W71.Sn.restrictionToSigmaRingHom_of_jets (p := p)) d e c up CC io t).2.2.1 hHT.2.2.1
  have hkey : ∀ i, io (chi p u) * σ (β (Pi.single i 1)) =
      ∑ j, (io.comp (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι) (openActionMatrixEntry p act u i j) * β (Pi.single j 1) := by
    intro i
    have h1 : io (chi p u) * σ (β (Pi.single i 1)) = β (fun j => openActionMatrixEntry p act u i j) := by
      rw [hβdef]
      simp only [beta, map_sum, map_mul, ht, hσ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← act_toV_single_eq_toV_matrix_row act c up hHT u i, hHT.2.2.2.2.2.1 u hu k]
      rw [map_mul]
      change io (chi p u) * (t k * io (u • (c k) (toV p (Pi.single i 1)))) =
        t k * (io (chi p u) * io (u • (c k) (toV p (Pi.single i 1))))
      ring
    rw [h1, hβdef, hlin]
    rfl
  have hL : PowerSeries.rescale (io (chi p u)) (PowerSeries.map σ (onS io β f)) =
      MvPowerSeries.subst (fun i => es (io (chi p u) * σ (β (Pi.single i 1))) - 1)
        (MvPowerSeries.map (σ.comp io) f) := by
    have hb' : MvPowerSeries.HasSubst (fun i => MvPowerSeries.map σ (es (β (Pi.single i 1)) - 1)) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
        change PowerSeries.constantCoeff (PowerSeries.map σ (es (β (Pi.single i 1)) - 1)) = 0
        rw [map_sub, map_one, coefficientAction_map_es, map_sub, binomial_constantCoeff_es, map_one, sub_self]
    have hχ : MvPowerSeries.HasSubst (fun _ : Unit => (io (chi p u)) • (PowerSeries.X : PowerSeries CC)) :=
      (PowerSeries.HasSubst.smul_X' _).const
    unfold onS
    rw [PowerSeries.map, MvPowerSeries.map_subst hb, MvPowerSeries.map_map, PowerSeries.rescale_eq_subst,
      PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply hb' hχ]
    congr 1
    funext i
    rw [← PowerSeries.subst_def, ← PowerSeries.rescale_eq_subst]
    change PowerSeries.rescale (io (chi p u)) (PowerSeries.map σ (es (β (Pi.single i 1)) - 1)) = _
    rw [map_sub, map_one, coefficientAction_map_es, map_sub, map_one, coefficientAction_rescale_es]
  have hR : onS io β (semilinearSeriesAction₂ p act u f) =
      MvPowerSeries.subst (fun i => es (∑ j, (io.comp (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι) (openActionMatrixEntry p act u i j) *
        β (Pi.single j 1)) - 1) (MvPowerSeries.map (σ.comp io) f) := by
    have hA : MvPowerSeries.HasSubst (fun i : Fin (d + 1 + e) => MvPowerSeries.map (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι
        ((∏ j, onePlusXPadicPow p j (openActionMatrixEntry p act u i j)) - 1)) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
        rw [MvPowerSeries.constantCoeff_map, map_sub, AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.constantCoeff_prod_padicBinomialPow p, map_one, sub_self,
          map_zero]
    have hA' : MvPowerSeries.HasSubst (fun i : Fin (d + 1 + e) => MvPowerSeries.map io
        (MvPowerSeries.map (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι ((∏ j, onePlusXPadicPow p j (openActionMatrixEntry p act u i j)) - 1))) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
        rw [MvPowerSeries.constantCoeff_map, MvPowerSeries.constantCoeff_map, map_sub,
          AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.constantCoeff_prod_padicBinomialPow p, map_one, sub_self, map_zero, map_zero]
    obtain ⟨g, hg⟩ : ∃ g : padicComplexPowerSeries p (d + 1 + e), g = fun I => u • MvPowerSeries.coeff I f := ⟨_, rfl⟩
    have hact : semilinearSeriesAction₂ p act u f = MvPowerSeries.subst (fun i : Fin (d + 1 + e) =>
        MvPowerSeries.map (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι ((∏ j, onePlusXPadicPow p j (openActionMatrixEntry p act u i j)) - 1)) g := by
      rw [hg]; rfl
    rw [hact]
    unfold onS
    rw [MvPowerSeries.map_subst hA, MvPowerSeries.subst_comp_subst_apply hA' hb]
    congr 1
    · funext i
      rw [MvPowerSeries.map_map, map_sub, map_one, map_prod, ← MvPowerSeries.coe_substAlgHom hb, map_sub,
        map_one, map_prod, MvPowerSeries.coe_substAlgHom hb]
      simp only [subst_es_sub_one_map_pw]
      rw [prod_es_eq_es_sum]
    · ext I
      simp only [MvPowerSeries.coeff_map, RingHom.comp_apply, hg]
      rw [hσ]
      rfl
  rw [hL, hR]
  simp only [hkey]

end
end AbsoluteGrothendieck.W71.Pn
