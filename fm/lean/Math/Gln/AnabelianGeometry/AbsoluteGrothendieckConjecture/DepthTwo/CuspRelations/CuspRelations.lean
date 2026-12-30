import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.GaussNormTrace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.GaussNormBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.TorsionPointRadius
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.TorsionPointEvaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Derivation

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.E MvPowerSeries Matrix Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem co_pderiv_mem {h : ℕ} {r : ℝ} (hr : 0 < r) {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) (i : Fin h) :
    pderiv (R := ℂ_[p]) i f ∈ tateAlgebraEqualRadius ℂ_[p] h r := by
  have hR : IsRestricted (fun _ : Fin h => r) f := hf
  show IsRestricted (fun _ : Fin h => r) (pderiv (R := ℂ_[p]) i f)
  have hinj : Function.Injective (fun t : Fin h →₀ ℕ => t + Finsupp.single i 1) :=
    add_left_injective _
  have h2 := (hR.comp hinj.tendsto_cofinite).mul_const r⁻¹
  rw [zero_mul] at h2
  have hP0 : ∀ t : Fin h →₀ ℕ, 0 ≤ t.prod (fun _ x => r ^ x) := fun t => by
    unfold Finsupp.prod
    exact Finset.prod_nonneg fun _ _ => pow_nonneg hr.le _
  refine squeeze_zero (fun t => mul_nonneg (norm_nonneg _) (hP0 t)) (fun t => ?_) h2
  simp only [Function.comp]
  rw [coeff_pderiv, norm_mul]
  have hp : (t + Finsupp.single i 1).prod (fun _ x => r ^ x) = t.prod (fun _ x => r ^ x) * r := by
    rw [Finsupp.prod_add_index' (fun _ => pow_zero r) (fun _ a b => pow_add r a b)]
    congr 1
    simp [Finsupp.prod_single_index]
  have hP := hP0 t
  have hn : ‖((t i : ℂ_[p]) + 1)‖ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one ℂ_[p] (t i + 1)
    push_cast at this
    exact this
  show ‖coeff (t + Finsupp.single i 1) f‖ * ‖((t i : ℂ_[p]) + 1)‖ * t.prod (fun _ x => r ^ x) ≤
    ‖coeff (t + Finsupp.single i 1) f‖ * (t + Finsupp.single i 1).prod (fun _ x => r ^ x) * r⁻¹
  rw [hp, show ‖coeff (t + Finsupp.single i 1) f‖ * (t.prod (fun _ x => r ^ x) * r) * r⁻¹ =
    ‖coeff (t + Finsupp.single i 1) f‖ * 1 * t.prod (fun _ x => r ^ x) by field_simp]
  gcongr

theorem co_X_mem {h : ℕ} (r : ℝ) (i : Fin h) :
    (X i : MvPowerSeries (Fin h) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] h r := by
  have : IsRestricted (fun _ : Fin h => r) (monomial (Finsupp.single i 1) (1 : ℂ_[p])) :=
    isRestricted_monomial _ _ _
  rw [← X_def] at this
  exact this

theorem invariantDerivation_mem_tateAlgebraEqualRadius {h : ℕ} {r : ℝ} (hr : 0 < r) {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) (i : Fin h) : invariantDerivationPadicComplex p i f ∈ tateAlgebraEqualRadius ℂ_[p] h r :=
  (tateAlgebraEqualRadius ℂ_[p] h r).mul_mem ((tateAlgebraEqualRadius ℂ_[p] h r).add_mem (tateAlgebraEqualRadius ℂ_[p] h r).one_mem
    (co_X_mem p r i)) (co_pderiv_mem p hr hf i)

theorem co_smul_mem {h : ℕ} {r : ℝ} (a : ℂ_[p]) {f : MvPowerSeries (Fin h) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) : a • f ∈ tateAlgebraEqualRadius ℂ_[p] h r := by
  rw [smul_eq_C_mul]
  exact (tateAlgebraEqualRadius ℂ_[p] h r).mul_mem (isRestricted_C _ a) hf

theorem directionalDerivation_mem_tateAlgebra {h : ℕ} {r : ℝ} (hr : 0 < r) (y : Fin h → ℂ_[p])
    {f : MvPowerSeries (Fin h) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    directionalDerivation p y f ∈ tateAlgebraEqualRadius ℂ_[p] h r :=
  (tateAlgebraEqualRadius ℂ_[p] h r).sum_mem fun i _ => co_smul_mem p (y i) (invariantDerivation_mem_tateAlgebraEqualRadius p hr hf i)

theorem directionalDerivation_add {h : ℕ} (y : Fin h → ℂ_[p]) (f g : MvPowerSeries (Fin h) ℂ_[p]) :
    directionalDerivation p y (f + g) = directionalDerivation p y f + directionalDerivation p y g := by
  unfold directionalDerivation invariantDerivationPadicComplex
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, mul_add, smul_add]

theorem directionalDerivation_zero {h : ℕ} (y : Fin h → ℂ_[p]) :
    directionalDerivation p y (0 : MvPowerSeries (Fin h) ℂ_[p]) = 0 := by
  unfold directionalDerivation invariantDerivationPadicComplex
  simp

theorem directionalDerivation_mul {h : ℕ} (y : Fin h → ℂ_[p]) (f g : MvPowerSeries (Fin h) ℂ_[p]) :
    directionalDerivation p y (f * g) = f * directionalDerivation p y g + directionalDerivation p y f * g := by
  unfold directionalDerivation invariantDerivationPadicComplex powerSeriesPartialDeriv
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul]
  ring

theorem directionalDerivation_sum {h : ℕ} (y : Fin h → ℂ_[p]) {ι : Type} (s : Finset ι)
    (f : ι → MvPowerSeries (Fin h) ℂ_[p]) :
    directionalDerivation p y (∑ j ∈ s, f j) = ∑ j ∈ s, directionalDerivation p y (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [directionalDerivation_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, directionalDerivation_add, ih]

theorem co_ev_sum {h : ℕ} {r : ℝ} {z : Fin h → ℂ_[p]} (hz : ∀ k, ‖z k‖ ≤ r) {ι : Type}
    (s : Finset ι) (F v : ι → MvPowerSeries (Fin h) ℂ_[p])
    (hF : ∀ j, F j ∈ tateAlgebraEqualRadius ℂ_[p] h r) (hv : ∀ j, v j ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    (∑ j ∈ s, F j * v j) ∈ tateAlgebraEqualRadius ℂ_[p] h r ∧
      evalCpPowerSeries p z (∑ j ∈ s, F j * v j) = ∑ j ∈ s, evalCpPowerSeries p z (F j) * evalCpPowerSeries p z (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [(tateAlgebraEqualRadius ℂ_[p] h r).zero_mem], by simp [evalCpPowerSeries_zero]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hm := (tateAlgebraEqualRadius ℂ_[p] h r).mul_mem (hF a) (hv a)
    refine ⟨(tateAlgebraEqualRadius ℂ_[p] h r).add_mem hm ih.1, ?_⟩
    rw [evalCpPowerSeries_add p hz hm ih.1, evalCpPowerSeries_mul p hz (hF a) (hv a), ih.2]

theorem co_toC_mem {h : ℕ} (k : ℕ) (f : padicIntMvPowerSeries p h) :
    seriesToPadicComplex p f ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) :=
  (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.bounded_mem (fun _ => ⟨torsionRadius_pos (p := p) k, torsionRadius_lt_one (p := p) k⟩)
    (h := seriesToPadicComplex p f) (fun t => norm_rankOneBaseCp_iota_le_one (p := p) (coeff t f))).1

theorem co_A_mem (hp2 : p ≠ 2) {h R : ℕ} (k : ℕ)
    (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]) (hM : isNullColMatrix Th) (i j : Fin R) :
    oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th i j ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) := by
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hT := (senMatrix_mem_tateAlgebra_gaussNorm_le p hp3 k Th hM i j).1
  unfold oneSubSenMatrix
  rw [Matrix.sub_apply, Matrix.one_apply]
  split_ifs
  · exact (tateAlgebraEqualRadius ℂ_[p] h _).sub_mem (tateAlgebraEqualRadius ℂ_[p] h _).one_mem hT
  · exact (tateAlgebraEqualRadius ℂ_[p] h _).sub_mem (tateAlgebraEqualRadius ℂ_[p] h _).zero_mem hT

theorem cuspRelationsOfParts_holds : cuspRelationsOfParts p := by
  intro hA hB hC H0 V _ _ _ _ _ _ g gen ρ e hp2 hHyp H a U hFox k Th hM hD
  obtain ⟨rh0, s, q, π, hs, hform, -, hU⟩ := hA H0 V g gen ρ e hp2 hHyp H a U hFox
  have hE := hB H0 V g gen ρ e hp2 hHyp H a U hFox k Th hM hD rh0 hU
  set F := oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th with hFdef
  set v : Fin (g * 2) → MvPowerSeries (Fin (g * 2)) ℂ_[p] := fun i => seriesToPadicComplex p (rh0 i) with hvdef
  have hr0 := torsionRadius_pos (p := p) k
  have hFm : ∀ i j, F i j ∈ tateAlgebraEqualRadius ℂ_[p] (g * 2) (torsionPointRadius p k) := co_A_mem p hp2 k Th hM
  have hvm : ∀ j, v j ∈ tateAlgebraEqualRadius ℂ_[p] (g * 2) (torsionPointRadius p k) := fun j => co_toC_mem p k _
  refine ⟨s, q k, π, v, hs, hvm, fun z hz i => hform k z hz i, fun y hy z hz => ?_⟩
  have hz' : ∀ m, ‖z m‖ ≤ torsionPointRadius p k := fun m => torsion_norm_le_levelRadius_of_one_add_pow_eq_one p k (z m) (hz m)
  have hEi : ∀ i, ∑ j, F i j * v j = logDerivation p (senMatrixConstTerm p Th) (v i) := fun i => congrFun hE i
  constructor
  · funext i
    have h1 := (co_ev_sum p hz' Finset.univ (F i) v (hFm i) hvm).2
    simp only [Matrix.mulVec, dotProduct, seriesMatrixEval, seriesVectorEval, Matrix.of_apply, Pi.zero_apply]
    rw [← h1, hEi i]
    exact (hC (g * 2) k (senMatrixConstTerm p Th) y (v i) (hvm i) hy z hz).1
  · funext i
    have hDv : ∀ j, directionalDerivation p y (v j) ∈ tateAlgebraEqualRadius ℂ_[p] (g * 2) (torsionPointRadius p k) :=
      fun j => directionalDerivation_mem_tateAlgebra p hr0 y (hvm j)
    have hDF : ∀ j, directionalDerivation p y (F i j) ∈ tateAlgebraEqualRadius ℂ_[p] (g * 2) (torsionPointRadius p k) :=
      fun j => directionalDerivation_mem_tateAlgebra p hr0 y (hFm i j)
    have h1 := co_ev_sum p hz' Finset.univ (F i) (fun j => directionalDerivation p y (v j)) (hFm i) hDv
    have h2 := co_ev_sum p hz' Finset.univ (fun j => directionalDerivation p y (F i j)) v hDF hvm
    simp only [Matrix.mulVec, dotProduct, seriesMatrixEval, seriesVectorEval, directionalDerivationVector, directionalDerivationMatrix, Matrix.of_apply,
      Pi.add_apply, Pi.zero_apply]
    rw [← h1.2, ← h2.2, ← evalCpPowerSeries_add p hz' h1.1 h2.1, ← Finset.sum_add_distrib]
    have h3 : ∑ j, (F i j * directionalDerivation p y (v j) + directionalDerivation p y (F i j) * v j) =
        directionalDerivation p y (∑ j, F i j * v j) := by
      rw [directionalDerivation_sum]
      exact Finset.sum_congr rfl fun j _ => (directionalDerivation_mul p y _ _).symm
    rw [h3, hEi i]
    exact (hC (g * 2) k (senMatrixConstTerm p Th) y (v i) (hvm i) hy z hz).2

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
