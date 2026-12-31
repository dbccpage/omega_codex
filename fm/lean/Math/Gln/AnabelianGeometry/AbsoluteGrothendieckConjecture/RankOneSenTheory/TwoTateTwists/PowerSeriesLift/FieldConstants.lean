import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.PowerSeriesLift.BinomialCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.PowerSeriesLift.LipschitzBounds

namespace AbsoluteGrothendieck.AbelRelationTateTwists.U

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄
  MvPowerSeries

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

theorem levelRadius_pos₃ (n : ℕ) : 0 < torsionPointRadius p n := by
  unfold torsionPointRadius; exact Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _

theorem levelRadius_lt_one (n : ℕ) : torsionPointRadius p n < 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  unfold torsionPointRadius
  apply Real.rpow_lt_one_of_one_lt_of_neg hp1
  have : (0 : ℝ) < (p : ℝ) ^ (n + 1) * ((p : ℝ) - 1) := by
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  exact div_neg_of_neg_of_pos (by norm_num) this

theorem binomialSeries_mem_tateAlgebra_levelRadius (n : ℕ) (c : ℤ_[p]) : padicBinomialSeries₂ (rankOneBaseCp p).ι c ∈ tateAlgebraEqualRadius ℂ_[p] 1 (torsionPointRadius p n) :=
  AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two.binomialSeries_mem_tateAlgebra _ AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_rankOneBaseCp_coe_le_one c _ (levelRadius_pos₃ n).le (levelRadius_lt_one n)

variable {m : ℕ} (Fd : gaussCompletedField p m)

theorem norm_cst_eq (a : ℂ_[p]) : ‖Fd.cst a‖ = ‖a‖ := by
  rw [Fd.cst_eq]
  have := Fd.ι_norm (AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.tateConst (fun _ => torsionPointRadius p m) a)
  exact this.trans (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_C _ a)

theorem lift_coeff (t u : ℤ_[p]) (J : ℕ) :
    coeff (Finsupp.single 0 J) (liftToGaussField Fd (map (rankOneBaseCp p).ι (onePlusXPadicPow p (0 : Fin 2) t * onePlusXPadicPow p (1 : Fin 2) u))) =
      Fd.ι ⟨padicBinomialSeries₂ (rankOneBaseCp p).ι t, binomialSeries_mem_tateAlgebra_levelRadius m t⟩ * Fd.cst ((rankOneBaseCp p).ι (Ring.choose u J)) := by
  have hg : (fun I : Fin 1 →₀ ℕ => coeff (Finsupp.single 0 (I 0) + Finsupp.single 1 ((Finsupp.single (0 : Fin 1) J) 0))
      (map (rankOneBaseCp p).ι (onePlusXPadicPow p (0 : Fin 2) t * onePlusXPadicPow p (1 : Fin 2) u))) =
      C ((rankOneBaseCp p).ι (Ring.choose u J)) * padicBinomialSeries₂ (rankOneBaseCp p).ι t := by
    funext I
    show _ = coeff I (C ((rankOneBaseCp p).ι (Ring.choose u J)) * padicBinomialSeries₂ (rankOneBaseCp p).ι t)
    rw [coeff_map, Finsupp.single_eq_same, coeff_pw2, map_mul, coeff_C_mul, coeff_padicBinomialSeries]
    ring
  have hm : C ((rankOneBaseCp p).ι (Ring.choose u J)) * padicBinomialSeries₂ (rankOneBaseCp p).ι t ∈ tateAlgebraEqualRadius ℂ_[p] 1 (torsionPointRadius p m) :=
    Subring.mul_mem _ (isRestricted_C _ _) (binomialSeries_mem_tateAlgebra_levelRadius m t)
  change liftToGaussField Fd _ (Finsupp.single 0 J) = _
  unfold liftToGaussField
  simp only []
  rw [dif_pos (hg ▸ hm)]
  set A : tateAlgebraEqualRadius ℂ_[p] 1 (torsionPointRadius p m) := ⟨padicBinomialSeries₂ (rankOneBaseCp p).ι t, binomialSeries_mem_tateAlgebra_levelRadius m t⟩ with hA
  set B : tateAlgebraEqualRadius ℂ_[p] 1 (torsionPointRadius p m) :=
    ⟨C ((rankOneBaseCp p).ι (Ring.choose u J)), isRestricted_C _ _⟩ with hB
  have hcB : Fd.cst ((rankOneBaseCp p).ι (Ring.choose u J)) = Fd.ι B := Fd.cst_eq _
  rw [hcB, ← map_mul]
  congr 1
  apply Subtype.ext
  show _ = padicBinomialSeries₂ (rankOneBaseCp p).ι t * C ((rankOneBaseCp p).ι (Ring.choose u J))
  exact hg.trans (mul_comm (C ((rankOneBaseCp p).ι (Ring.choose u J)) : MvPowerSeries (Fin 1) ℂ_[p])
    (padicBinomialSeries₂ (rankOneBaseCp p).ι t))

theorem lift_binomialSeries_mul_eq (t u : ℤ_[p]) :
    liftToGaussField Fd (map (rankOneBaseCp p).ι (onePlusXPadicPow p (0 : Fin 2) t * onePlusXPadicPow p (1 : Fin 2) u)) =
      C (Fd.ι ⟨padicBinomialSeries₂ (rankOneBaseCp p).ι t, binomialSeries_mem_tateAlgebra_levelRadius m t⟩) * map Fd.cst (padicBinomialSeries₂ (rankOneBaseCp p).ι u) := by
  ext J
  have hJ : J = Finsupp.single 0 (J 0) := Finsupp.unique_single J
  rw [hJ, lift_coeff, coeff_C_mul, coeff_map, coeff_padicBinomialSeries, Finsupp.single_eq_same]

end

end AbsoluteGrothendieck.AbelRelationTateTwists.U
