import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.ChainRule

namespace AbsoluteGrothendieck.W71.Sn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ}

def restrictionToSigmaHom (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) : padicComplexPowerSeries p h →+* PowerSeries CC :=
  (substAlgHom (R := CC) (hasSubst_es_single_sub_one β)).toRingHom.comp (MvPowerSeries.map io)

theorem restrictionToSigmaHom_apply (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (f : padicComplexPowerSeries p h) :
    restrictionToSigmaHom io β f = onS io β f := by
  simp [restrictionToSigmaHom, onS, coe_substAlgHom]

theorem onS_add (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (f g : padicComplexPowerSeries p h) :
    onS io β (f + g) = onS io β f + onS io β g := by
  simp only [← restrictionToSigmaHom_apply, map_add]

theorem onS_mul₂ (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (f g : padicComplexPowerSeries p h) :
    onS io β (f * g) = onS io β f * onS io β g := by
  simp only [← restrictionToSigmaHom_apply, map_mul]

theorem onS_C (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (a : ℂ_[p]) :
    onS io β (C a) = PowerSeries.C (io a) := by
  unfold onS
  rw [MvPowerSeries.map_C, subst_C]
  rfl

theorem onS_X (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (i : Fin h) :
    onS io β (X i) = es (β (Pi.single i 1)) - 1 := by
  unfold onS
  rw [MvPowerSeries.map_X, subst_X (hasSubst_es_single_sub_one β)]

theorem onS_one (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) :
    onS io β (1 : padicComplexPowerSeries p h) = 1 := by
  rw [← restrictionToSigmaHom_apply, map_one]

theorem onZ_mul (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (f g : padicIntMvPowerSeries p h) :
    onZ io β (f * g) = onZ io β f * onZ io β g := by
  unfold onZ
  rw [map_mul, onS_mul₂]

theorem onZ_th_single (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (i : Fin h) :
    onZ io β (th p (Pi.single i 1)) = es (β (Pi.single i 1)) := by
  unfold onZ
  rw [(AbsoluteGrothendieck.IwasawaAlgebraModules.BinomialCharacter.binomialCharacterProperties_holds p h).2.2.1 i, map_add, map_one, MvPowerSeries.map_X, onS_add, onS_one,
    onS_X]
  ring

theorem onZ_th_neg (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (i : Fin h) :
    onZ io β (th p (-Pi.single i 1)) = es (-β (Pi.single i 1)) := by
  have h1 : onZ io β (th p (-Pi.single i 1)) * es (β (Pi.single i 1)) = 1 := by
    rw [← onZ_th_single, ← onZ_mul, ← (AbsoluteGrothendieck.IwasawaAlgebraModules.BinomialCharacter.binomialCharacterProperties_holds p h).1, neg_add_cancel,
      (AbsoluteGrothendieck.IwasawaAlgebraModules.BinomialCharacter.binomialCharacterProperties_holds p h).2.1]
    unfold onZ
    rw [map_one, onS_one]
  have h2 : es (-β (Pi.single i 1)) * es (β (Pi.single i 1)) = 1 := by
    rw [← expSeries_add₅, neg_add_cancel, expSeries_zero₅]
  calc onZ io β (th p (-Pi.single i 1))
      = onZ io β (th p (-Pi.single i 1)) * (es (-β (Pi.single i 1)) * es (β (Pi.single i 1))) := by
        rw [h2, mul_one]
    _ = es (-β (Pi.single i 1)) := by
        rw [mul_comm (es _) (es _), ← mul_assoc, h1, one_mul]

theorem hasSubst_map_th_neg_single_sub_one : HasSubst (fun i : Fin h =>
    (MvPowerSeries.map (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p) (th p (-Pi.single i 1)) - 1 : padicComplexPowerSeries p h)) := by
  refine hasSubst_of_constantCoeff_zero fun i => ?_
  have hc : MvPowerSeries.constantCoeff (th p (-Pi.single i 1 : Fin h → ℤ_[p])) = 1 := by
    unfold th
    rw [map_prod]
    exact Finset.prod_eq_one fun j _ => AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.constantCoeff_padicBinomialPow_eq_one j _
  rw [map_sub, map_one, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hc, map_one, sub_self]

theorem onS_invA (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (f : padicComplexPowerSeries p h) :
    onS io β (groupInversionSubst p f) = PowerSeries.rescale (-1) (onS io β f) := by
  have hw := hasSubst_map_th_neg_single_sub_one (p := p) (h := h)
  have hz := hasSubst_es_single_sub_one (p := p) β
  have hL : onS io β (groupInversionSubst p f) = subst (fun i : Fin h => es (-β (Pi.single i 1)) - 1)
      (MvPowerSeries.map io f) := by
    unfold onS groupInversionSubst
    rw [MvPowerSeries.map_subst hw, subst_comp_subst_apply (hw.map io) hz]
    congr 1
    funext i
    have := onZ_th_neg io β i
    unfold onZ onS at this
    rw [map_sub, map_one, subst_sub hz, this]
    rw [← substAlgHom_apply hz, map_one]
  have hR : PowerSeries.rescale (-1) (onS io β f) = subst (fun i : Fin h => es (-β (Pi.single i 1)) - 1)
      (MvPowerSeries.map io f) := by
    unfold onS
    rw [PowerSeries.rescale_eq, MvPowerSeries.rescale_eq_subst,
      subst_comp_subst_apply hz (HasSubst.smul_X _)]
    congr 1
    funext i
    rw [← MvPowerSeries.rescale_eq_subst, ← PowerSeries.rescale_eq, map_sub, map_one, es, es,
      PowerSeries.rescale_rescale, mul_neg_one]
  rw [hL, hR]

end
end AbsoluteGrothendieck.W71.Sn
