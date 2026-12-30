import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CoefficientDerivations.RestrictionCoefficients

namespace AbsoluteGrothendieck.TransportRankOne.Der
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem derivation_beta_single {g h : ℕ} (G : GaussField₂ p g) {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC}
    (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) {D : Fin g → G.CC → G.CC} (hD : isLogDerivations (G.ext hL) D) (k : Fin g)
    (c : Fin g → (padicRationalSpace p h →+ ℂ_[p])) (i : Fin h) :
    D k (beta p G.io G.θ c (Pi.single i 1)) = G.θ k * G.io (c k (Pi.single i 1)) := by
  have hDk := isSubfieldDerivation_of_isLogDerivations G hL hD k
  have hθ : ∀ j, G.θ j ∈ L := fun j => gaussVariable_mem_FF (G.ext hL) j
  have hio : ∀ z, G.io z ∈ G.C' := fun z => (G.memIffMemRangeEmbedding _).2 ⟨z, rfl⟩
  unfold beta
  rw [subfieldDerivation_sum hDk _ _ fun j _ => mul_mem (hθ j) (hDk.1 (hio _))]
  have ht : ∀ j, D k (G.θ j * G.io (c j (toV p (Pi.single i 1)))) =
      if k = j then G.θ j * G.io (c j (Pi.single i 1)) else 0 := by
    intro j
    have hy : D k (G.θ j) = if k = j then G.θ j else 0 := (hD k).2.2.2.2.1 j
    rw [hDk.2.2.2.1 _ (hθ j) _ (hDk.1 (hio _)), hDk.2.2.2.2 _ (hio _), hy, toV_single_one₃]
    split_ifs <;> simp [mul_comm]
  simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem coefficientwiseDerivation_restriction {g h : ℕ} (G : GaussField₂ p g) (β : (Fin h → ℤ_[p]) → G.CC) {L : Subfield G.CC} {x0 : G.CC}
    {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) {D : Fin g → G.CC → G.CC} (hD : isLogDerivations (G.ext hL) D)
    (hβFF : ∀ a, β a ∈ G.FF) (f : padicComplexPowerSeries p h) (c : Fin g → (padicRationalSpace p h →+ ℂ_[p]))
    (hβ : β = beta p G.io G.θ c) :
    (∀ n, PowerSeries.coeff n (onS G.io β f) ∈ G.FF) ∧ ∀ k, CoefficientwiseDerivation₂ (D k) (onS G.io β f) =
      PowerSeries.C (G.θ k) * PowerSeries.X * onS G.io β (auxiliaryDerivationDatum p (c k) f) := by
  have ha0 : ∀ i : Fin h, PowerSeries.constantCoeff (es (β (Pi.single i 1)) - 1) = 0 := fun i => constantCoeff_exp_sub_one _
  have haFF : ∀ i : Fin h, es (β (Pi.single i 1)) - 1 ∈ subfieldCoeffSeries G.FF := fun i => expSeries_sub_one_mem_subfieldSeries (hβFF _)
  have haL : ∀ i : Fin h, es (β (Pi.single i 1)) - 1 ∈ subfieldCoeffSeries L := fun i => expSeries_sub_one_mem_subfieldSeries (FF_le_of_genOver₂ G hL (hβFF _))
  have hF : ∀ d, MvPowerSeries.coeff d (MvPowerSeries.map G.io f) ∈ G.C' := fun d => by
    rw [MvPowerSeries.coeff_map]
    exact (G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩
  refine ⟨subst_mem_subfieldCoeffSeries ha0 haFF fun d => constantSubfield_le_FF G (hF d), fun k => ?_⟩
  have hDk := isSubfieldDerivation_of_isLogDerivations G hL hD k
  have hCR := coeffChainRule_of_coeff_mem_constants hDk ha0 haL (MvPowerSeries.map G.io f) hF
  unfold coeffDerivationChainRule at hCR
  unfold onS
  rw [hCR]
  have hDa : ∀ i : Fin h, CoefficientwiseDerivation₂ (D k) (es (β (Pi.single i 1)) - 1) =
      PowerSeries.C (G.θ k * G.io (c k (Pi.single i 1))) * PowerSeries.X * es (β (Pi.single i 1)) := by
    intro i
    rw [coeffDerivation_sub hDk (expSeries_mem_subfieldSeries (FF_le_of_genOver₂ G hL (hβFF _))) (one_mem _), coefficientwiseDerivation_one hDk, sub_zero,
      coeffDerivation_expSeries hDk (FF_le_of_genOver₂ G hL (hβFF _)), hβ, derivation_beta_single G hL hD k c i]
  simp only [hDa]
  unfold auxiliaryDerivationDatum invariantDerivationPadicComplex powerSeriesPartialDeriv
  rw [map_sum, subst_sum ha0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul (MvPowerSeries.map G.io), map_add (MvPowerSeries.map G.io), map_one (MvPowerSeries.map G.io),
    MvPowerSeries.map_C, MvPowerSeries.map_X, map_pderiv_polydiscSeries]
  rw [MvPowerSeries.subst_mul (hasSubst_of_constantCoeff_eq_zero ha0), MvPowerSeries.subst_mul (hasSubst_of_constantCoeff_eq_zero ha0), MvPowerSeries.subst_C,
    MvPowerSeries.subst_add (hasSubst_of_constantCoeff_eq_zero ha0), MvPowerSeries.subst_X (hasSubst_of_constantCoeff_eq_zero ha0), subst_one_of_constantCoeff_eq_zero ha0]
  change _ = PowerSeries.C (G.θ k) * PowerSeries.X * (PowerSeries.C (G.io (c k (Pi.single i 1))) * _)
  rw [map_mul PowerSeries.C]
  ring

end
end AbsoluteGrothendieck.TransportRankOne.Der
