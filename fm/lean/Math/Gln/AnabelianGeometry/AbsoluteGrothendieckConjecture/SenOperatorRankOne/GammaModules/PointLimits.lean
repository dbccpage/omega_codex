import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.TorsionPointNormalForm.TaylorCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.TorsionPointNormalForm.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.CocycleDerivative

namespace AbsoluteGrothendieck.SenOperatorRankOne.A

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem padicSeriesEval_eq (x : ℂ_[p]) (f : padicIntSeries p) :
    padicSeriesEval p x f = seriesEvalCp x (MvPowerSeries.map (rankOneBaseCp p).ι f) := by
  unfold padicSeriesEval seriesEvalCp
  congr 1

theorem map_pderiv_padicIntSeries (f : padicIntSeries p) :
    (MvPowerSeries.map (rankOneBaseCp p).ι (pderiv (R := ℤ_[p]) (0 : Fin 1) f) : MvPowerSeries (Fin 1) ℂ_[p]) =
      pderiv (R := ℂ_[p]) (0 : Fin 1) (MvPowerSeries.map (rankOneBaseCp p).ι f) := by
  ext n
  rw [coeff_map, coeff_pderiv, coeff_pderiv, coeff_map, map_mul, map_add, map_natCast, map_one]

theorem pderiv_C_mul_oneVar (c : ℂ_[p]) (h : MvPowerSeries (Fin 1) ℂ_[p]) :
    pderiv (R := ℂ_[p]) (0 : Fin 1) (MvPowerSeries.C c * h) = MvPowerSeries.C c * pderiv (R := ℂ_[p]) 0 h := by
  rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]

theorem evC_one_apply (x : ℂ_[p]) (i j : Fin R) :
    (1 : Matrix (Fin R) (Fin R) ℂ_[p]) i j =
      seriesEvalCp x (MvPowerSeries.map (rankOneBaseCp p).ι ((1 : Matrix (Fin R) (Fin R) (padicIntSeries p)) i j)) := by
  by_cases h : i = j
  · subst h
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
    exact (seriesEvalInVariable_one 0 x).symm
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne h, map_zero]
    simp [seriesEvalCp]

theorem pderiv_one_apply (i j : Fin R) :
    pderiv (R := ℂ_[p]) (0 : Fin 1)
      (MvPowerSeries.map (rankOneBaseCp p).ι ((1 : Matrix (Fin R) (Fin R) (padicIntSeries p)) i j)) = 0 := by
  by_cases h : i = j
  · subst h; rw [Matrix.one_apply_eq, map_one, pderiv_one]
  · rw [Matrix.one_apply_ne h, map_zero, map_zero]

theorem cocycleDiffQuotEntry_mem (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) (a : ℤ_[p]) (i j : Fin R)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) : cocycleDiffQuotEntry U a i j ∈ tateAlgebraEqualRadius ℂ_[p] 1 r :=
  Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _) (map_padicIntSeries_mem_and_gaussNorm_le_one _ r hr0 hr1).1

theorem diffQuotLimitAtPoint_holds : diffQuotLimitAtPoint := by
  intro hS2n p _ hp3 R m0 U hG T hTm hTs n x hx
  set r := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n with hrdef
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hr1 : r < 1 := (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius_bounds (Fact.out : p.Prime) n).2
  have hrR : r ∈ admissibleNormRadii ℂ_[p] p := (multFormalGroupFunctions p hp3).rho_mem n
  have hT : ∀ i j, (T i j : MvPowerSeries (Fin 1) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := hTm r hrR
  have hS : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in 𝓝[≠] (1 : ℤ_[p]), ∀ i j,
      polyradiusGaussNorm (fun _ : Fin 1 => r)
        (@HSub.hSub (rankOneBaseCp p).PS (rankOneBaseCp p).PS (rankOneBaseCp p).PS _ (cocycleDiffQuotEntry U a i j) (T i j)) ≤ ε := by
    intro ε hε
    filter_upwards [hS2n p hp3 R m0 U hG T hTm hTs n ε hε] with a ha i j
    have e : MvPowerSeries.C ((rankOneBaseCp p).ι (a - 1))⁻¹ * (cocycleBaseChangeCp p U a - 1) i j - T i j =
        @HSub.hSub (rankOneBaseCp p).PS (rankOneBaseCp p).PS (rankOneBaseCp p).PS _ (cocycleDiffQuotEntry U a i j) (T i j) := by
      rw [Matrix.sub_apply, AbsoluteGrothendieck.SenOperatorRankOne.A.cocycleBaseChangeCp_sub_one]
      rfl
    have := ha i j
    rw [e] at this
    exact this
  have hent1 : ∀ a i j, (((rankOneBaseCp p).ι (a - 1))⁻¹ • ((U a).map (padicSeriesEval p x) - 1)) i j =
      seriesEvalCp x (cocycleDiffQuotEntry U a i j) := by
    intro a i j
    rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, padicSeriesEval_eq, evC_one_apply x i j,
      smul_eq_mul]
    show _ * (seriesEvalInVariable 0 x _ - seriesEvalInVariable 0 x _) = seriesEvalInVariable 0 x _
    rw [← seriesEvalInVariable_sub 0 hx (map_padicIntSeries_mem_and_gaussNorm_le_one _ r hr0.le hr1).1 (map_padicIntSeries_mem_and_gaussNorm_le_one _ r hr0.le hr1).1,
      ← seriesEvalInVariable_C_mul, ← map_sub]
    rfl
  have hent2 : ∀ a i j, (((rankOneBaseCp p).ι (a - 1))⁻¹ •
      (U a).map (fun f => padicSeriesEval p x (MvPowerSeries.pderiv (R := ℤ_[p]) (0 : Fin 1) f))) i j =
      seriesEvalCp x (pderiv (R := ℂ_[p]) (0 : Fin 1) (cocycleDiffQuotEntry U a i j)) := by
    intro a i j
    rw [Matrix.smul_apply, Matrix.map_apply, padicSeriesEval_eq, map_pderiv_padicIntSeries, smul_eq_mul, cocycleDiffQuotEntry,
      pderiv_C_mul_oneVar]
    have e1 : pderiv (R := ℂ_[p]) (0 : Fin 1) (MvPowerSeries.map (rankOneBaseCp p).ι
        (U a i j - (1 : Matrix (Fin R) (Fin R) (padicIntSeries p)) i j)) =
        pderiv (R := ℂ_[p]) (0 : Fin 1) (MvPowerSeries.map (rankOneBaseCp p).ι (U a i j)) := by
      rw [map_sub (MvPowerSeries.map (rankOneBaseCp p).ι), map_sub (pderiv (R := ℂ_[p]) (0 : Fin 1)),
        pderiv_one_apply, sub_zero]
    rw [e1]
    exact (seriesEvalInVariable_C_mul 0 x _ _).symm
  refine ⟨?_, ?_⟩
  · refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hS (ε / 2) (half_pos hε)] with a ha
    set t : MvPowerSeries (Fin 1) ℂ_[p] := T i j with ht
    show dist ((((rankOneBaseCp p).ι (a - 1))⁻¹ • ((U a).map (padicSeriesEval p x) - 1)) i j) (seriesEvalCp x t) < ε
    rw [hent1, dist_eq_norm]
    show ‖seriesEvalInVariable 0 x (cocycleDiffQuotEntry U a i j) - seriesEvalInVariable 0 x t‖ < ε
    rw [← seriesEvalInVariable_sub 0 hx (cocycleDiffQuotEntry_mem U a i j r hr0.le hr1) (hT i j)]
    exact lt_of_le_of_lt ((seriesEvalInVariable_le 0 hx (Subring.sub_mem _ (cocycleDiffQuotEntry_mem U a i j r hr0.le hr1)
      (hT i j))).trans (ha i j)) (half_lt_self hε)
  · refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hS (ε * r / 2) (by positivity)] with a ha
    set t : MvPowerSeries (Fin 1) ℂ_[p] := T i j with ht
    show dist ((((rankOneBaseCp p).ι (a - 1))⁻¹ •
      (U a).map (fun f => padicSeriesEval p x (MvPowerSeries.pderiv (R := ℤ_[p]) (0 : Fin 1) f))) i j)
      (seriesEvalCp x (pderiv (R := ℂ_[p]) (0 : Fin 1) t)) < ε
    rw [hent2, dist_eq_norm]
    have hD := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateDerivBound_thm (C' := ℂ_[p]) (g := 1) (fun _ => r) (fun _ => hr0) 0
    have hQm := cocycleDiffQuotEntry_mem U a i j r hr0.le hr1
    obtain ⟨hdQ, -⟩ := hD _ hQm
    have hTt : t ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := hT i j
    obtain ⟨hdT, -⟩ := hD t hTt
    obtain ⟨-, hdb⟩ := hD (cocycleDiffQuotEntry U a i j - t) (Subring.sub_mem _ hQm hTt)
    show ‖seriesEvalInVariable 0 x (pderiv (R := ℂ_[p]) (0 : Fin 1) (cocycleDiffQuotEntry U a i j)) -
      seriesEvalInVariable 0 x (pderiv (R := ℂ_[p]) (0 : Fin 1) t)‖ < ε
    have hdQ' : pderiv (R := ℂ_[p]) (0 : Fin 1) (cocycleDiffQuotEntry U a i j) ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := hdQ
    have hdT' : pderiv (R := ℂ_[p]) (0 : Fin 1) t ∈ tateAlgebraEqualRadius ℂ_[p] 1 r := hdT
    rw [← seriesEvalInVariable_sub 0 hx hdQ' hdT', ← map_sub]
    have hdm : pderiv (R := ℂ_[p]) (0 : Fin 1) (cocycleDiffQuotEntry U a i j - t) ∈
        tateAlgebraEqualRadius ℂ_[p] 1 r := by
      rw [map_sub]; exact Subring.sub_mem _ hdQ' hdT'
    refine lt_of_le_of_lt ((seriesEvalInVariable_le 0 hx hdm).trans hdb) ?_
    rw [div_lt_iff₀ hr0]
    have := ha i j
    calc polyradiusGaussNorm (fun _ : Fin 1 => r) (cocycleDiffQuotEntry U a i j - t)
        ≤ ε * r / 2 := this
      _ < ε * r := half_lt_self (by positivity)

end

end AbsoluteGrothendieck.SenOperatorRankOne.A
