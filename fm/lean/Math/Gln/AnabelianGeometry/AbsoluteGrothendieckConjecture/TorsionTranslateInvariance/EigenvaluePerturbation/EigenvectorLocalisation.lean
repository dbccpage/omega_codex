import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigenvaluePerturbation.DifferentialOperator

namespace AbsoluteGrothendieck.W72.Core
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

open Matrix
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {ι : Type} [Fintype ι]
  {r μ δ : ℝ} {l0 : ι → CC} {E : Matrix ι ι (PowerSeries CC)} {y : CC}

def farRowsPart (l0 : ι → CC) (μ : ℝ) (y : CC) (v : ι → PowerSeries CC) : ι → PowerSeries CC := fun i =>
  if ‖l0 i - y‖ ≤ μ then 0 else v i

theorem vecGaussNorm_farRowsPart_le (hr : 0 ≤ r) (v : ι → PowerSeries CC) : vecGaussNorm r (farRowsPart l0 μ y v) ≤ vecGaussNorm r v :=
  vecGaussNorm_le (fun i => by
    simp only [farRowsPart]; split_ifs
    · rw [closedDiscGaussNorm_zero]; exact vecGaussNorm_nonneg hr
    · exact vecGaussNorm_ge i) (vecGaussNorm_nonneg hr)

theorem gaussNorm_farRows_op_growth (hr : 0 < r) (hrμ : r⁻¹ ≤ μ) (hδ : 0 ≤ δ) (hδμ : δ < μ) (hE : ∀ i j, Bd r δ (E i j))
    {μp : ℝ} (hμp : μ < μp) (hμp' : ∀ i, ¬ ‖l0 i - y‖ ≤ μ → μp ≤ ‖l0 i - y‖)
    {w : ι → PowerSeries CC} (hw : ∀ i, isBoundedOnClosedDisc r (w i))
    (hlt : δ / μ * vecGaussNorm r w < vecGaussNorm r (farRowsPart l0 μ y w)) :
    μp * vecGaussNorm r (farRowsPart l0 μ y w) ≤ vecGaussNorm r (farRowsPart l0 μ y (perturbedDiffOperator l0 E y w)) ∧
      δ / μ * vecGaussNorm r (perturbedDiffOperator l0 E y w) < vecGaussNorm r (farRowsPart l0 μ y (perturbedDiffOperator l0 E y w)) := by
  have hμ : 0 < μ := (inv_pos.mpr hr).trans_le hrμ
  set a := vecGaussNorm r (farRowsPart l0 μ y w) with ha
  set b := vecGaussNorm r w with hb
  have hb0 : 0 ≤ b := vecGaussNorm_nonneg hr.le
  have ha0 : 0 < a := lt_of_le_of_lt (by positivity) hlt
  have hδb : δ * b < μ * a := by
    have := mul_lt_mul_of_pos_left hlt hμ
    rwa [← mul_assoc, mul_div_cancel₀ _ hμ.ne'] at this
  obtain ⟨i0, hi0⟩ := exists_closedDiscGaussNorm_eq_vecGaussNorm ha0
  have hoff : ¬ ‖l0 i0 - y‖ ≤ μ := by
    intro hD; simp only [farRowsPart, if_pos hD, closedDiscGaussNorm_zero] at hi0; linarith
  simp only [farRowsPart, if_neg hoff] at hi0
  have hwb : ∀ i, Bd r b (w i) := vecGaussNorm_bd hw
  have hEw : ∀ i, Bd r (δ * b) ((E *ᵥ w) i) := cop_mulVec_bd hr.le hδ hb0 hE hwb
  have hEB : ∀ i j, isBoundedOnClosedDisc r (E i j) := fun i j => isBoundedOnClosedDisc_of_bd (hE i j)
  set Lw := perturbedDiffOperator l0 E y w with hLw
  have hsplit : Lw i0 = PowerSeries.C (l0 i0 - y) * w i0 +
      (PowerSeries.derivative (R := CC) (w i0) + (E *ᵥ w) i0) := by
    simp only [hLw, perturbedDiffOperator]; ring
  have hmain : μp * a ≤ closedDiscGaussNorm r (PowerSeries.C (l0 i0 - y) * w i0) := by
    rw [closedDiscGaussNorm_C_mul hr.le _ (hw i0), hi0]
    exact mul_le_mul_of_nonneg_right (hμp' i0 hoff) ha0.le
  have hrest : closedDiscGaussNorm r (PowerSeries.derivative (R := CC) (w i0) + (E *ᵥ w) i0) < μp * a := by
    refine (closedDiscGaussNorm_le_of_bound (c := max (μ * a) (δ * b)) (bd_add hr.le (bd_mono (bd_deriv hr (bound_closedDiscGaussNorm (hw i0))) ?_)
      (bd_mono (hEw i0) (le_max_right _ _)))).trans_lt ?_
    · rw [hi0, div_eq_mul_inv, mul_comm]
      exact (mul_le_mul_of_nonneg_right hrμ ha0.le).trans (le_max_left _ _)
    · exact max_lt (mul_lt_mul_of_pos_right hμp ha0) (hδb.trans (mul_lt_mul_of_pos_right hμp ha0))
  have hL0 : μp * a ≤ closedDiscGaussNorm r (Lw i0) := by
    rw [hsplit]
    exact hmain.trans (closedDiscGaussNorm_le_add_of_lt hr.le (isBoundedOnClosedDisc_mul hr.le (isBoundedOnClosedDisc_C _) (hw i0))
      (isBoundedOnClosedDisc_add hr.le (isBoundedOnClosedDisc_deriv hr (hw i0)) (cop_mulVec_B hr.le hEB hw i0)) (hrest.trans_le hmain))
  have h1 : μp * a ≤ vecGaussNorm r (farRowsPart l0 μ y Lw) := by
    refine hL0.trans (le_of_eq_of_le ?_ (vecGaussNorm_ge i0))
    simp only [farRowsPart, if_neg hoff]
  refine ⟨h1, ?_⟩
  set a' := vecGaussNorm r (farRowsPart l0 μ y Lw)
  have ha' : 0 < a' := lt_of_lt_of_le (mul_pos (hμ.trans hμp) ha0) h1
  have hLb : vecGaussNorm r Lw ≤ max a' (μ * b) := by
    refine vecGaussNorm_le (fun i => ?_) (le_max_of_le_left ha'.le)
    by_cases hD : ‖l0 i - y‖ ≤ μ
    · refine le_max_of_le_right (closedDiscGaussNorm_le_of_bound ?_)
      refine bd_add hr.le (bd_add hr.le (bd_mono (bd_deriv hr (hwb i)) ?_)
        (bd_mono (bd_mul hr.le (bd_C _) (hwb i)) ?_)) (bd_mono (hEw i) ?_)
      · rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right hrμ hb0
      · exact mul_le_mul_of_nonneg_right hD hb0
      · exact mul_le_mul_of_nonneg_right hδμ.le hb0
    · refine le_max_of_le_left (le_of_eq_of_le ?_ (vecGaussNorm_ge (v := farRowsPart l0 μ y Lw) i))
      simp only [farRowsPart, if_neg hD]
  have hk : δ / μ < 1 := (div_lt_one hμ).mpr hδμ
  have hk0 : 0 ≤ δ / μ := by positivity
  refine (mul_le_mul_of_nonneg_left hLb hk0).trans_lt ?_
  rw [mul_max_of_nonneg _ _ hk0]
  refine max_lt (by nlinarith) ?_
  rw [div_mul_eq_mul_div, show δ * (μ * b) / μ = δ * b by field_simp]
  exact hδb.trans_le ((mul_le_mul_of_nonneg_right hμp.le ha0.le).trans h1)

end
end AbsoluteGrothendieck.W72.Core
