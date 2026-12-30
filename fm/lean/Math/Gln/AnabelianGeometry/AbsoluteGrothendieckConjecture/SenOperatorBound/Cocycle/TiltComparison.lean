import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Cocycle.CongruenceModP
namespace AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCocycle
open AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.TruncatedMagnusSeries

theorem co_rho_pow (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (n : ℕ) :
    (p : ℝ)⁻¹ ≤ torsionPointRadius p n ^ (p ^ n) := by
  unfold torsionPointRadius
  have hp : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hp0 : 0 < (p : ℝ) := by linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_neg_one]
  apply Real.rpow_le_rpow_of_exponent_le hp.le
  have hpn : 0 < (p : ℝ) ^ n := by positivity
  have key : -(1 : ℝ) / ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1)) * ((p ^ n : ℕ) : ℝ) =
      -(1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    push_cast
    rw [pow_succ]
    field_simp
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  rw [key, neg_le_neg_iff, div_le_one (by positivity)]
  nlinarith

theorem wordDerivativeNormBound_holds₂ (p : ℕ) [Fact p.Prime] : WordDerivativeNormBound p := by
  intro hCOC hP H0 F _ _ _ _ _ _ ρ R b μ hB hM
  have h0 := hP.1
  have hp2 : p ≠ 2 := hB.1
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  set Cb := AbsoluteGrothendieck.SenDataFromTilt.T1.TiltField p
  set TD := AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltData p hp2 with hTD
  have hCl : TiltCongruentCocyclesDerivatives p TD :=
    AbsoluteGrothendieck.SenDataFromTilt.Claim.tiltCongruentCocyclesDerivatives_of_pieces AbsoluteGrothendieck.SenDataFromTilt.CharP.charP_tilt_descent_basis (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_three_le hp3)
      (AbsoluteGrothendieck.SenDataFromTilt.Top.derivative_eq_zero_of_fixed_by_open_subgroup p hp3 (AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂.tateSenTraceCp_of_tiltData p hp3 TD) (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_three_le hp3))
      hp3 TD
  obtain ⟨hv0, hv1, hcn, -, -, -, -⟩ := AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.tiltRadiiCofinal_holds p hp3 Cb TD
  set vb : Cb := TD.eps 0 - 1 with hvb
  have hUb : isIntegralContinuousCocycle p H0 (ScaledWordBasisMatrix p (padicIntReduction p Cb) vb ρ b μ) :=
    hCOC hP H0 F ρ R b μ hB hM Cb (padicIntReduction p Cb) vb TD.isom (TD.orbit_cont vb)
      (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.norm_padicIntReduction_le Cb) (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.smul_padicIntReduction Cb) hv0 hv1
  have hUn : ∀ n, isIntegralContinuousCocycle p H0 (ScaledWordBasisMatrix p (rankOneBaseCp p).ι (sharpRadiusElement p TD vb n) ρ b μ) := fun n =>
    hCOC hP H0 F ρ R b μ hB hM ℂ_[p] (rankOneBaseCp p).ι _ (rankOneBaseCp p).isom ((rankOneBaseCp p).orbit_cont _)
      (fun z => (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm z).le) (fun σ x => AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) σ x)
      (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.sharpRadiusElement_norm_pos_and_lt_one TD vb n hv0 hv1).1 (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.sharpRadiusElement_norm_pos_and_lt_one TD vb n hv0 hv1).2
  have : Nonempty (List (Fin R)) := ⟨[]⟩
  obtain ⟨c0, hc⟩ := hCl (List (Fin R)) H0 (ScaledWordBasisMatrix p (padicIntReduction p Cb) vb ρ b μ)
    (fun n => ScaledWordBasisMatrix p (rankOneBaseCp p).ι (sharpRadiusElement p TD vb n) ρ b μ) hB.2.1 hUb hUn
    (fun n σ hσ i j => co_modp p TD ρ b μ h0 hM vb hv0 hv1 n σ hσ i j)
  refine ⟨c0, fun n => ⟨sharpRadiusElement p TD vb n, (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.sharpRadiusElement_norm_pos_and_lt_one TD vb n hv0 hv1).1,
    (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.sharpRadiusElement_norm_pos_and_lt_one TD vb n hv0 hv1).2, ?_, fun σ hσ => ((hUn n).1 σ hσ).1, hc n⟩⟩
  rw [hcn n]
  exact co_rho_pow p hp3 n
end AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCocycle
