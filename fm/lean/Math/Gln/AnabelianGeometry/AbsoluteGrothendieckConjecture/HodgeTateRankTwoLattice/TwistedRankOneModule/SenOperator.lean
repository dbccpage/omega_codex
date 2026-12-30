import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.TwistedRankOneModule.GaussNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.CyclotomicRadii
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Derivative

namespace AbsoluteGrothendieck.HodgeTateRankTwoLattice.Kx

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two AbsoluteGrothendieck.SenOperatorRankOne.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def toFormalGroupFunction (f : MvPowerSeries (Fin 1) ℂ_[p]) : (rankOneBaseCp p).PS := f

def algebraicElementStabilizer (a : PadicAlgCl p) : Subgroup (padicInertiaSubgroup p) :=
  (IntermediateField.adjoin ℚ_[p] ({a} : Set (PadicAlgCl p))).fixingSubgroup.comap
    (padicInertiaSubgroup p).subtype

theorem algebraicElementStabilizer_open (a : PadicAlgCl p) : IsOpen (algebraicElementStabilizer a : Set (padicInertiaSubgroup p)) := by
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] ({a} : Set (PadicAlgCl p))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  rw [algebraicElementStabilizer, Subgroup.coe_comap]
  exact (IntermediateField.fixingSubgroup_isOpen _).preimage continuous_subtype_val

theorem algebraicElementStabilizer_smul (a : PadicAlgCl p) (σ : padicInertiaSubgroup p) (hσ : σ ∈ algebraicElementStabilizer a) :
    σ • (a : ℂ_[p]) = a := by
  have h1 := Subgroup.mem_comap.1 hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at h1
  have h2 := h1 a (IntermediateField.subset_adjoin _ _ (Set.mem_singleton a))
  show (σ : padicAbsGaloisGroup p) • (a : ℂ_[p]) = a
  rw [padicAbsGalois_smul_coe]
  exact congrArg _ h2

theorem twisted_action_expMulLogSeries (hp3 : 3 ≤ p) (e : padicInertiaSubgroup p → ℤ_[p]) (lam x : ℂ_[p]) (σ : padicInertiaSubgroup p)
    (hl : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • lam - lam = (rankOneBaseCp p).ι (e σ)) (hx : σ • x = x) :
    senSemilinearAction p hp3 (fun σ => fun _ _ : Fin 1 => padicBinomialSeries₂ (RingHom.id ℤ_[p]) (e σ)) σ
        (fun _ => toFormalGroupFunction (expMulLogSeries (-(lam - x)))) =
      fun _ => toFormalGroupFunction (expMulLogSeries (-(lam - x)) * expMulLogSeries ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1) * x)) := by
  funext i
  show (∑ j : Fin 1, (MvPowerSeries.map (rankOneBaseCp p).ι (padicBinomialSeries₂ (RingHom.id ℤ_[p]) (e σ)) :
      MvPowerSeries (Fin 1) ℂ_[p]) *
        AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries.formalActionOnSeries (AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p) σ (expMulLogSeries (-(lam - x)))) =
    (expMulLogSeries (-(lam - x)) * expMulLogSeries ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1) * x) :
      MvPowerSeries (Fin 1) ℂ_[p])
  rw [Fin.sum_univ_one, expMulLogSeries_bin, expMulLogSeries_actAll hp3, expMulLogSeries_mul, expMulLogSeries_mul]
  congr 1
  have hs : σ • (-(lam - x)) = -(σ • lam - x) := by
    have hx' : galoisExtendCompletion (σ : padicAbsGaloisGroup p) x = x := hx
    show galoisExtendCompletion (σ : padicAbsGaloisGroup p) (-(lam - x)) = -(galoisExtendCompletion (σ : padicAbsGaloisGroup p) lam - x)
    rw [map_neg, map_sub, hx']
  rw [hs, map_sub, map_one, ← hl]
  ring

theorem vnorm_rank_one_eq_gauss_norm (r : ℝ) (f : MvPowerSeries (Fin 1) ℂ_[p]) :
    vectorGaussNorm r (fun _ : Fin 1 => toFormalGroupFunction f) = polyradiusGaussNorm (fun _ : Fin 1 => r) f := by
  unfold vectorGaussNorm
  exact ciSup_const

theorem sen_operator_binomial_cocycle_eq_smul (hp3 : 3 ≤ p) (H0 : Subgroup (padicInertiaSubgroup p)) (e : padicInertiaSubgroup p → ℤ_[p]) (lam : ℂ_[p])
    (hlam : ∀ σ ∈ H0, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • lam - lam = (rankOneBaseCp p).ι (e σ))
    (D : senModuleData (rankOneBaseCp p) (multFormalGroupData p hp3) (multFormalGroupFunctions p hp3))
    (hsenData : IsSenDataOfCocycle p hp3 H0 (fun σ => fun _ _ : Fin 1 => padicBinomialSeries₂ (RingHom.id ℤ_[p]) (e σ)) D)
    (hR : D.R = 1) (i j : Fin 1) :
    D.T (Fin.cast hR.symm i) (Fin.cast hR.symm j) =
      (MvPowerSeries.C lam : (rankOneBaseCp p).PS) * (multFormalGroupFunctions p hp3).sF := by
  obtain ⟨hR0, hH, -, hPin⟩ := hsenData
  set U : padicInertiaSubgroup p → Matrix (Fin 1) (Fin 1) (padicIntSeries p) :=
    fun σ => fun _ _ : Fin 1 => padicBinomialSeries₂ (RingHom.id ℤ_[p]) (e σ) with hU
  set ι := (rankOneBaseCp p).ι with hι
  set r := torsionPointRadius p 0 with hrdef
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hp0 _)
    (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.rho_ge_half p hp3 0)
  have hr1 : r < 1 := AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.rho_lt_one p 0
  set r' := (r + 1) / 2 with hr'def
  have hrr : r < r' := by rw [hr'def]; linarith
  have hr'1 : r' < 1 := by rw [hr'def]; linarith
  set om := expConvergenceRadius p with hom
  have hom0 : 0 < om := expConvergenceRadius_pos
  set L' := logSeriesGaussNorm p r' with hL'
  have hL'0 : 0 ≤ L' := logSeriesGaussNorm_nn r'
  set L := logSeriesGaussNorm p r with hL
  have hL0 : 0 ≤ L := logSeriesGaussNorm_nn r
  have hε : 0 < om / (L' + 1) := div_pos hom0 (by linarith)
  obtain ⟨a, ha⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt lam hε
  set x : ℂ_[p] := (a : ℂ_[p]) with hx
  set μ := lam - x with hμdef
  have hμn : ‖μ‖ < om / (L' + 1) := by rw [hμdef, ← dist_eq_norm]; exact ha
  have hμ : ‖-μ‖ * om⁻¹ * L' ≤ 1 := by
    rw [norm_neg]
    have h1 : ‖μ‖ * om⁻¹ ≤ (L' + 1)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hom0, ← div_eq_inv_mul]
      exact hμn.le
    calc ‖μ‖ * om⁻¹ * L' ≤ (L' + 1)⁻¹ * L' := mul_le_mul_of_nonneg_right h1 hL'0
      _ ≤ 1 := by rw [inv_mul_le_iff₀ (by linarith)]; linarith
  have hvmem : expMulLogSeries (-μ) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := expMulLogSeries_mem hr0.le hrr hr'1 (-μ) hμ
  have hlog : (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
    AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.lb_log_mem hr0.le hr1
  set Hv := D.H ⊓ algebraicElementStabilizer a with hHv
  have hHvo : IsOpen (Hv : Set (padicInertiaSubgroup p)) := by
    rw [hHv, Subgroup.coe_inf]; exact D.H_open.inter (algebraicElementStabilizer_open a)
  have hact : ∀ σ ∈ Hv, senSemilinearAction p hp3 U σ (fun _ => toFormalGroupFunction (expMulLogSeries (-μ))) =
      fun _ => toFormalGroupFunction (expMulLogSeries (-μ) * expMulLogSeries (ι (inertiaCyclotomicCharVal p σ - 1) * x)) := fun σ hσ =>
    twisted_action_expMulLogSeries hp3 e lam x σ (hlam σ (hH hσ.1)) (algebraicElementStabilizer_smul a σ hσ.2)
  set t : padicInertiaSubgroup p → ℂ_[p] := fun σ => ι (inertiaCyclotomicCharVal p σ - 1) with ht
  have ht0 : Tendsto t (𝓝 1) (𝓝 0) := by
    have hc : Continuous t :=
      (rankOneBaseCp p).ι_cont.comp (inertiaCyclotomicChar_cont.sub continuous_const)
    have h1 := hc.tendsto 1
    have e1 : t 1 = 0 := by
      show ι (inertiaCyclotomicCharVal p 1 - 1) = 0
      rw [show inertiaCyclotomicCharVal p 1 = 1 by simp [inertiaCyclotomicCharVal], sub_self, map_zero]
    rwa [e1] at h1
  set A := ‖x‖ * om⁻¹ * L with hA
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.2 hom0.le)) hL0
  set B := ‖x‖ * om⁻¹ * L' with hB
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.2 hom0.le)) hL'0
  set G := polyradiusGaussNorm (fun _ : Fin 1 => r) (expMulLogSeries (-μ)) with hG
  have hG0 : 0 ≤ G := discGaussNorm_nonneg r _
  have hδ : 0 < (A + B + 1)⁻¹ := inv_pos.2 (by linarith)
  have hev : ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), ‖t σ‖ < (A + B + 1)⁻¹ := by
    have := ht0 (Metric.ball_mem_nhds 0 hδ)
    filter_upwards [this] with σ hσ
    simpa [Metric.mem_ball, dist_zero_right] using hσ
  have hDiff : hasSenDerivative₂ p hp3 r D.H U (fun _ => toFormalGroupFunction (expMulLogSeries (-μ)))
      (fun _ => toFormalGroupFunction (MvPowerSeries.C x * (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) *
        expMulLogSeries (-μ))) := by
    refine ⟨fun _ => hvmem, fun _ => Subring.mul_mem _ (Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₈ r x) hlog)
      hvmem, Hv, hHvo, inf_le_left, fun σ hσ hχ => ?_, ?_⟩
    · rw [hact σ hσ]
      funext i
      show (expMulLogSeries (-μ) * expMulLogSeries (ι (inertiaCyclotomicCharVal p σ - 1) * x) : MvPowerSeries (Fin 1) ℂ_[p]) =
        (expMulLogSeries (-μ) : MvPowerSeries (Fin 1) ℂ_[p])
      rw [hχ, sub_self, map_zero, zero_mul, expMulLogSeries_zero, mul_one]
    · have hS : ∀ᶠ σ in 𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1}] (1 : padicInertiaSubgroup p),
          σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1 ∧ ‖t σ‖ < (A + B + 1)⁻¹ :=
        (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds hev)).mono fun σ h => ⟨h.1.1, h.1.2, h.2⟩
      refine squeeze_zero' (Eventually.of_forall fun σ => ?_) (hS.mono fun σ hσ => ?_)
        (?_ : Tendsto (fun σ => G * (‖t σ‖ * A ^ 2))
          (𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1}] (1 : padicInertiaSubgroup p)) (𝓝 0))
      · exact Real.iSup_nonneg fun _ => discGaussNorm_nonneg r _
      · obtain ⟨hσH, hχ, hsmall⟩ := hσ
        have htne : t σ ≠ 0 := by
          intro h0
          apply hχ
          have : ‖(inertiaCyclotomicCharVal p σ - 1 : ℤ_[p])‖ = 0 := by
            rw [← AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe]; exact norm_eq_zero.2 h0
          exact sub_eq_zero.1 (norm_eq_zero.1 this)
        have htA : ‖t σ‖ * A ≤ 1 := by
          have h1 : ‖t σ‖ * (A + B + 1) < 1 := by
            rw [← lt_div_iff₀ (by linarith), one_div]; exact hsmall
          nlinarith [norm_nonneg (t σ)]
        have htB : ‖t σ * x‖ * om⁻¹ * L' ≤ 1 := by
          have h1 : ‖t σ‖ * (A + B + 1) < 1 := by
            rw [← lt_div_iff₀ (by linarith), one_div]; exact hsmall
          have e2 : ‖t σ * x‖ * om⁻¹ * L' = ‖t σ‖ * B := by rw [norm_mul, hB]; ring
          rw [e2]; nlinarith [norm_nonneg (t σ)]
        have hEt : expMulLogSeries (t σ * x) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := expMulLogSeries_mem hr0.le hrr hr'1 _ htB
        have hQmem : (MvPowerSeries.C (t σ)⁻¹ * (expMulLogSeries (t σ * x) - 1) -
            MvPowerSeries.C x * (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p])) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
          Subring.sub_mem _ (Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₈ r _)
            (Subring.sub_mem _ hEt (Subring.one_mem _))) (Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₈ r x) hlog)
        have hQ := gaussNorm_expMulLog_difference_quotient_le hr0 hr1 (t σ) x htne htA
        rw [hact σ hσH]
        show vectorGaussNorm r (fun _ : Fin 1 => toFormalGroupFunction
            ((MvPowerSeries.C (t σ)⁻¹ : MvPowerSeries (Fin 1) ℂ_[p]) *
            (expMulLogSeries (-μ) * expMulLogSeries (t σ * x) - expMulLogSeries (-μ)) -
            (MvPowerSeries.C x : MvPowerSeries (Fin 1) ℂ_[p]) *
              (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) * expMulLogSeries (-μ))) ≤ _
        have e4 : (MvPowerSeries.C (t σ)⁻¹ : MvPowerSeries (Fin 1) ℂ_[p]) *
            (expMulLogSeries (-μ) * expMulLogSeries (t σ * x) - expMulLogSeries (-μ)) -
            (MvPowerSeries.C x : MvPowerSeries (Fin 1) ℂ_[p]) *
              (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) * expMulLogSeries (-μ) =
            expMulLogSeries (-μ) * (MvPowerSeries.C (t σ)⁻¹ * (expMulLogSeries (t σ * x) - 1) -
              MvPowerSeries.C x * (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p])) := by ring
        rw [e4, vnorm_rank_one_eq_gauss_norm]
        calc polyradiusGaussNorm (fun _ : Fin 1 => r) (expMulLogSeries (-μ) * (MvPowerSeries.C (t σ)⁻¹ *
              (expMulLogSeries (t σ * x) - 1) - MvPowerSeries.C x * (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p])))
            ≤ G * polyradiusGaussNorm (fun _ : Fin 1 => r) (MvPowerSeries.C (t σ)⁻¹ *
              (expMulLogSeries (t σ * x) - 1) - MvPowerSeries.C x * (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p])) :=
              discGaussNorm_mul_le r hr0.le _ _ hvmem hQmem
          _ ≤ G * (‖t σ‖ * A ^ 2) := mul_le_mul_of_nonneg_left hQ hG0
      · have h1 : Tendsto (fun σ => ‖t σ‖) (𝓝 (1 : padicInertiaSubgroup p)) (𝓝 0) := by
          simpa using ht0.norm
        have h2 := ((h1.mul_const (A ^ 2)).const_mul G).mono_left
          (nhdsWithin_le_nhds (s := {σ | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1}))
        simpa using h2
  have hw := (hPin 0).1 _ _ hDiff
  have h0 := congrFun hw 0
  have hdsP : (multFormalGroupFunctions p hp3).ds (toFormalGroupFunction (expMulLogSeries (-μ))) =
      (MvPowerSeries.C (-μ) : (rankOneBaseCp p).PS) * toFormalGroupFunction (expMulLogSeries (-μ)) := ds_expMulLogSeries hp3 (-μ)
  have hwP : toFormalGroupFunction (MvPowerSeries.C x * (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) *
      expMulLogSeries (-μ)) = (MvPowerSeries.C x : (rankOneBaseCp p).PS) * (multFormalGroupFunctions p hp3).sF *
        toFormalGroupFunction (expMulLogSeries (-μ)) := rfl
  have hmv : (Matrix.mulVec (fun i j => D.T (Fin.cast hR0.symm i) (Fin.cast hR0.symm j))
      (fun _ : Fin 1 => toFormalGroupFunction (expMulLogSeries (-μ)))) 0 =
      D.T (Fin.cast hR0.symm 0) (Fin.cast hR0.symm 0) * toFormalGroupFunction (expMulLogSeries (-μ)) := by
    simp [Matrix.mulVec, dotProduct]
  have hE0 : toFormalGroupFunction (expMulLogSeries (-μ)) ≠ 0 := expMulLogSeries_ne (p := p) (-μ)
  have key : (D.T (Fin.cast hR0.symm 0) (Fin.cast hR0.symm 0) -
      (MvPowerSeries.C lam : (rankOneBaseCp p).PS) * (multFormalGroupFunctions p hp3).sF) *
        toFormalGroupFunction (expMulLogSeries (-μ)) = 0 := by
    rw [hmv, hdsP, hwP] at h0
    have hl : (MvPowerSeries.C lam : (rankOneBaseCp p).PS) =
        (MvPowerSeries.C x : (rankOneBaseCp p).PS) - (MvPowerSeries.C (-μ) : (rankOneBaseCp p).PS) := by
      rw [← map_sub, hμdef, neg_sub, sub_sub_cancel]
    rw [hl]
    linear_combination (-1 : (rankOneBaseCp p).PS) * h0
  have hT0 := sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_right hE0)
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  exact hT0

end

end AbsoluteGrothendieck.HodgeTateRankTwoLattice.Kx
