import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.DecompositionDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.CoordinateGaloisAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.InverseCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.FrobeniusLogarithm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.DeterminantTrace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.TateInvariants

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem exists_frobeniusDifferenceDecomposition_trace (hp3 : 3 ≤ p) (h1c : AbsoluteGrothendieck.GaussFieldAbelConverse.TateTwistH1VanishingCp) {R N : ℕ}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))}
    {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))} (hB : Bare p d e R act c up U T)
    {H : Subgroup (padicInertiaSubgroup p)} {x : Fin N → Fin (d + 1 + e) → ℤ_[p]} {φ : Fin N → ℂ_[p] → ℂ_[p]}
    (hCD : CuspClassDecomposition p act U T H x φ) :
    ∃ (μ : padicComplexPowerSeries p (d + 1 + e)) (a : Fin N → MvPowerSeries (Fin 1) ℂ_[p]) (B : padicComplexPowerSeries p (d + 1 + e)),
      memAllTateAlgebras μ ∧ isFrobeniusDifferenceDecomposition c up x T.trace μ a B := by
  obtain ⟨hHT, H0, H1, n1, c', -, hH1, -, -, -, ⟨th, u, hL⟩, hSen⟩ := hB
  obtain ⟨-, -, -, -, hH, hHG, hx, w, cc, ν, μ, νc, hνc, hσ, -⟩ := hCD
  choose a ha0 ha using fun i => exists_series_of_tateTwist_cocycle hp3 h1c hH (νc i) (hνc i)
  have hu : ∀ i l, up l (toV p (x i)) = 0 := fun i l => Tp.up_toV_eq_zero_of_weight_one hp3 hHT hH hHG (fun σ h => hx σ h i) l
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  let Ψ := substAlgHom (R := ℂ_[p]) (Y_hasSubst (c := c) (up := up))
  have hΨ : ∀ G, fromFormalCoordinates c up G = Ψ G := fromFormalCoordinates_eq_substAlgHom
  have hinj : ∀ G G', Ψ G = Ψ G' → G = G' := fun G G' h => by
    rw [← Phi_Psi hHT G, hΨ, h, ← hΨ, Phi_Psi hHT]
  have hPP : ∀ g, Ψ (toFormalCoordinates c up g) = g := fun g => (hΨ _).symm.trans (Psi_Phi hHT g)
  set F := toFormalCoordinates c up T.trace with hF
  set Mu := toFormalCoordinates c up (MvPowerSeries.map (rankOneBaseCp p).ι μ) with hMu
  refine ⟨MvPowerSeries.map (rankOneBaseCp p).ι μ, a, F - C (p : ℂ_[p])⁻¹ * rescale (fun _ => (p : ℂ_[p])) F - partialEulerOperator₂ Mu -
    ∑ i, oneVarSubst (a i) (linearFormInCoordinates c up (x i)), fun r hr => ?_, ha0, hu,
    tate_coeff_eq_zero_of_fixed_by_open_subgroup hp3 (V := H ⊓ H1) (hH.inter hH1) _ fun σ hs => ?_, by ring⟩
  · obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr
    exact AbsoluteGrothendieck.MultivariableSenOperator.J.mem_tateAlgebraEqualRadius_of_norm_coeff_le_one₃ hr0 hr1 (AbsoluteGrothendieck.PolydiscTaylorSeries.Gd.polydisc_tay_int μ)
  obtain ⟨e1, e2, e3, e4⟩ := hσ σ hs.1
  have hact : ∀ g, semilinearSeriesAction₂ p act σ g = Ψ (coordinateGaloisTwistRingHom σ (toFormalCoordinates c up g)) := fun g => by
    conv_lhs => rw [← Psi_Phi hHT g, galoisAction_fromFormalCoordinates hHT σ (hHG hs.1), hΨ, sig_eq_s]
  have hE : ∀ G, senDerivation₂ p d e c th (Ψ G) = Ψ (partialEulerOperator₂ G) := fun G => by rw [← hΨ, E_fromFormalCoordinates_eq_partialEuler hHT hL, hΨ]
  set g := MvPowerSeries.map (rankOneBaseCp p).ι (cc σ) with hg
  have hg1 : constantCoeff g = 1 := by rw [hg, constantCoeff_map, e2, map_one]
  have hmul : ∀ y z, senDerivation₂ p d e c th (y * z) = senDerivation₂ p d e c th y * z + y * senDerivation₂ p d e c th z := fun y z => by
    simp only [senDerivation₂, Derivation.leibniz, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
  have t1 := derivation_det_eq_det_mul_trace_sub (senDerivation₂ p d e c th) (fun y z => by simp only [senDerivation₂, map_add, mul_add, Finset.sum_add_distrib])
    hmul _ _ _ ((hSen th u hL).1 σ hs.2)
  have t2 : (T.map (semilinearSeriesAction₂ p act σ)).trace = Ψ (coordinateGaloisTwist σ F) := by
    have : F = ∑ i, toFormalCoordinates c up (T i i) := hinj _ _ (by simp only [hF, hPP, map_sum]; rfl)
    rw [this, sig_eq_s, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => hact _
  have t3 : (cocycleOverPadicComplex p U σ).det = C ((rankOneBaseCp p).ι ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p])) * g := by
    rw [← map_C, hg, ← map_mul, ← e1, RingHom.map_det]; rfl
  have hC0 : senDerivation₂ p d e c th (C ((rankOneBaseCp p).ι ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]))) = 0 := by simp [senDerivation₂]
  rw [t2, t3, hmul, hC0, zero_mul, zero_add, mul_assoc, ← mul_E_mvPowerSeriesLog hHT hL g hg1] at t1
  have t4 := mul_left_cancel₀ (by rintro h; simp [h] at hg1) (mul_left_cancel₀
    (((inertiaCyclotomicChar p σ ^ w).isUnit.map (rankOneBaseCp p).ι).map C).ne_zero t1)
  set La := toFormalCoordinates c up (mvPowerSeriesLog g) with hLa
  have t5 : partialEulerOperator₂ La = coordinateGaloisTwist σ F - F := hinj _ _ (by rw [← hE, hPP, t4, map_sub, hPP])
  have hm : ∀ f : padicIntMvPowerSeries p (d + 1 + e), MvPowerSeries.map (algebraMap ℚ_[p] ℂ_[p]) (f.map PadicInt.Coe.ringHom) =
      MvPowerSeries.map (rankOneBaseCp p).ι f := fun f => by
    ext I; rw [coeff_map, coeff_map, coeff_map, GaussFieldAbelConverse.Ch.rankOneBaseCp_iota]; rfl
  have h1 : constantCoeff ((cc σ).map (PadicInt.Coe.ringHom (p := p))) = 1 := by rw [constantCoeff_map, e2, map_one]
  have t6 := congrArg (MvPowerSeries.map (algebraMap ℚ_[p] ℂ_[p])) e3
  rw [map_sub, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_mul, map_C, map_natCast (algebraMap ℚ_[p] ℂ_[p]),
    map_flog_eq_mvPowerSeriesLog_map _ h1, map_flog_eq_mvPowerSeriesLog_map (ConfigurationProductFibres.frob p _) ((constantCoeff_subst_eq_constantCoeff constantCoeff_one_add_X_pow_sub_one _).trans h1), map_frobenius_eq_frobeniusSubstCp_map, hm, hm, ← hg,
    mvPowerSeriesLog_frC g hg1, e4, ← hPP (mvPowerSeriesLog g), ← hLa, ← hΨ, frobeniusSubstCp_fromFormalCoordinates hHT, hΨ, hΨ, map_add, map_sub, map_sum,
    map_subst_action_eq_galoisAction_map, hact, ← hMu] at t6
  simp only [map_push_eq_fromFormalCoordinates hHT, hΨ] at t6
  have t7 : ∑ i, oneVarSubst (substExpSubOne₂ (νc i σ)) (linearFormInCoordinates c up (x i)) + (coordinateGaloisTwist σ Mu - Mu) =
      La - C (p : ℂ_[p])⁻¹ * rescale (fun _ => (p : ℂ_[p])) La := hinj _ _ (by
    have h2 : (C (p : ℂ_[p])⁻¹ * C (p : ℂ_[p]) : padicComplexPowerSeries p (d + 1 + e)) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hp0, map_one]
    have h3 : Ψ (C (p : ℂ_[p])⁻¹) = C (p : ℂ_[p])⁻¹ := Ψ.commutes _
    rw [map_add, map_sub, map_sub, map_sum, map_mul, h3, hMu, hPP, ← hMu, sig_eq_s]
    linear_combination C (p : ℂ_[p])⁻¹ * t6 - (∑ i, Ψ (oneVarSubst (substExpSubOne₂ (νc i σ)) (linearFormInCoordinates c up (x i))) +
      (Ψ (coordinateGaloisTwistRingHom σ Mu) - MvPowerSeries.map (rankOneBaseCp p).ι μ) - Ψ La) * h2)
  have t8 := congrArg partialEulerOperator₂ t7
  rw [euler_add₂, euler_sub₂, euler_sub₂, euler_sum₂, euler_C_mul_rescale, euler_sig_comm, t5, map_sub] at t8
  have t9 : ∀ i, partialEulerOperator₂ (oneVarSubst (substExpSubOne₂ (νc i σ)) (linearFormInCoordinates c up (x i))) =
      coordinateGaloisTwist σ (oneVarSubst (a i) (linearFormInCoordinates c up (x i))) - oneVarSubst (a i) (linearFormInCoordinates c up (x i)) := fun i => by
    rw [euler_comp_Lx (hu i), ha i σ hs.1, sig_comp_Lx (hu i) (Tp.smul_form_toV_eq_of_weight_one hHT (hHG hs.1) (hx σ hs.1 i)), oneVarSubst,
      subst_sub (hasSubst_of_constantCoeff_zero fun _ => by simp [linearFormInCoordinates])]
    rfl
  simp only [t9, Finset.sum_sub_distrib] at t8
  rw [sig_eq_s, map_sub, map_sub, map_sub, map_sum, ← sig_eq_s σ (C _ * _), sig_C_inv_mul_rescale]
  simp only [sig_eq_s] at t8 ⊢
  linear_combination -t8

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
