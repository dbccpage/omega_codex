import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenBaseChangeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.LogarithmAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.BinomialSeries.Main

namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

abbrev identityLatticeMap (p h : ℕ) [Fact p.Prime] : Fin h → Fin h → ℤ_[p] := fun i => Pi.single i 1

theorem vM_identityLatticeMap (a : padicRationalSpace p h) : vM p (identityLatticeMap p h) a = a := by
  funext k
  simp only [vM]
  rw [Finset.sum_eq_single k (fun i _ hi => by simp [identityLatticeMap, hi.symm]) (by simp)]
  simp [identityLatticeMap]

theorem th_identityLatticeMap_sub_one (i : Fin h) : th p (identityLatticeMap p h i) - 1 = X i := by
  rw [(AbsoluteGrothendieck.IwasawaAlgebraModules.BinomialCharacter.binomialCharacterProperties_holds (p := p) h).2.2.1 i]
  ring

theorem psh_identityLatticeMap (f : padicIntMvPowerSeries p h) : psh p (identityLatticeMap p h) f = f := by
  unfold psh
  rw [show (fun i : Fin h => th p (identityLatticeMap p h i) - 1) = X from funext th_identityLatticeMap_sub_one, subst_self]
  rfl

theorem pshC_one_identityLatticeMap (f : padicComplexPowerSeries p h) : twistedSubstitutionCp p 1 (identityLatticeMap p h) f = f := by
  unfold twistedSubstitutionCp
  have e1 : (fun i : Fin h => MvPowerSeries.map (rankOneBaseCp p).ι (th p (identityLatticeMap p h i) - 1)) = X := by
    funext i
    rw [th_identityLatticeMap_sub_one, map_X]
  have e2 : MvPowerSeries.map (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] 1) f = f := by
    ext I
    simp
  rw [e1, e2, subst_self]
  rfl

theorem senOperator_matrix_eq (hE : SenCommutesTwistedEquivariantMap p) (hp3 : 3 ≤ p) {d e R : ℕ} {act act' : OpenInertiaAction p (d + 1 + e)}
    {c c' : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up up' : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    (hHT : openActionHodgeTateData p d e act c up) (hHT' : openActionHodgeTateData p d e act' c' up') (H : Subgroup (padicInertiaSubgroup p))
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hHa : ∀ τ ∈ H, τ ∈ act.G ∧ τ ∈ act'.G ∧ act' τ = act τ)
    {H0 H1 H0' H1' : Subgroup (padicInertiaSubgroup p)}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))}
    {T T' : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))} {n1 n1' : ℕ} {c1 c1' : ℝ}
    (hS : isSenOperatorOnSeries p d e act c up H0 H1 U T n1 c1)
    (hS' : isSenOperatorOnSeries p d e act' c' up' H0' H1' U T' n1' c1') : T' = T := by
  obtain ⟨th', u', hL'⟩ := hS'.2.2.2.2.1
  have hCj : IsConjugationBy p 1 (MulEquiv.refl (padicInertiaSubgroup p)) := fun τ => by simp
  have hItw : IntertwinesAlong₂ p act act' (MulEquiv.refl (padicInertiaSubgroup p)) (identityLatticeMap p (d + 1 + e)) H :=
    ⟨hH, fun τ hτ => ⟨(hHa τ hτ).1, (hHa τ hτ).2.1, fun a => by
      simp only [MulEquiv.refl_apply, vM_identityLatticeMap, (hHa τ hτ).2.2]⟩⟩
  have h1 : ∀ σ, (1 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))).map (semilinearSeriesAction₂ p act' σ) = 1 :=
    fun σ => Matrix.map_one _ (by rw [action_eq_powerSeriesActionRingHom, map_zero])
      (by rw [action_eq_powerSeriesActionRingHom, map_one])
  have h := hE hp3 d e d e act act' c up c' up' hHT hHT' 1 (MulEquiv.refl _) (identityLatticeMap p (d + 1 + e))
    H hCj hItw R R H0 H1 H0' H1' U U T T' n1 n1' c1 c1' hS hS' 0 1
    (fun i j => by
      rw [Matrix.one_apply]
      split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _)
    (fun τ _ => by
      rw [h1, Matrix.one_mul, Matrix.mul_one, MulEquiv.refl_apply, cocycleOverPadicComplex]
      ext i j : 2
      simp only [Matrix.map_apply, psh_identityLatticeMap]) th' u' hL'
  have h0 : (1 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))).map (senDerivation₂ p d e c' th') = 0 := by
    ext i j : 2
    rw [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp [senDerivation₂]
  rw [h0, zero_add, Matrix.mul_one, Matrix.one_mul] at h
  rw [h]
  ext i j : 2
  simp only [Matrix.map_apply, pshC_one_identityLatticeMap]

end
end AbsoluteGrothendieck.W71.Ex
