import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.PlaneCycles
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.MaximalIndependentFamily
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.ConstantClassData

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Top
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane (SrcAtEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : ClosedSurfaceClasses.Up.L0.CtxAtEveryPrime p} {M : ClosedSurfaceClasses.Up.L0.ModAtEveryPrime X} {z : ClosedSurfaceClasses.Up.L0.PtAtEveryPrime M} (s : SrcAtEveryPrime z)

def planeKoszulCycleAtEveryPrime (r l : Fin M.R) : Fin M.R → IteratedPowerSeries s.G.CC :=
  (ex (s.β (s.δ r)) (s.γ (s.δ r)) - 1) • (Pi.single l 1 : Fin M.R → IteratedPowerSeries s.G.CC) -
    (ex (s.β (s.δ l)) (s.γ (s.δ l)) - 1) • (Pi.single r 1 : Fin M.R → IteratedPowerSeries s.G.CC)

def planeKoszulCombinationsAtEveryPrime : Set (Fin M.R → IteratedPowerSeries s.G.CC) := {η | ∃ a : Fin M.R → Fin M.R → padicIntMvPowerSeries p M.h,
  η = fun r => s.iwasawaToPlane ((∑ i : Fin M.R, ∑ l : Fin M.R, a i l • ClosedSurfaceClasses.kos p s.δ i l) r)}

theorem planeKoszulCycle_eq_iwasawaToPlane_koszul_atEveryPrime (ho : s.OnP) (r l : Fin M.R) : planeKoszulCycleAtEveryPrime s r l = fun i => s.iwasawaToPlane (ClosedSurfaceClasses.kos p s.δ r l i) := by
  obtain ⟨j, jz, -, hj⟩ := exists_ringHom_planeRestriction_iwasawaToPlane_atEveryPrime s ho
  funext i
  simp only [planeKoszulCycleAtEveryPrime, ← ho.2.1]
  rw [hj]
  simp only [ClosedSurfaceClasses.kos, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, map_sub, map_mul, map_one,
    apply_ite jz, map_zero]

theorem exists_eq_sum_of_mem_planeKoszulCombinations_atEveryPrime (ho : s.OnP) {η : Fin M.R → IteratedPowerSeries s.G.CC} (hη : η ∈ planeKoszulCombinationsAtEveryPrime s) :
    ∃ a : Fin M.R × Fin M.R → padicIntMvPowerSeries p M.h, η = ∑ q, s.iwasawaToPlane (a q) • planeKoszulCycleAtEveryPrime s q.1 q.2 := by
  obtain ⟨a, rfl⟩ := hη
  obtain ⟨j, jz, -, hj⟩ := exists_ringHom_planeRestriction_iwasawaToPlane_atEveryPrime s ho
  refine ⟨fun q => a q.1 q.2, funext fun r => ?_⟩
  simp only [planeKoszulCycle_eq_iwasawaToPlane_koszul_atEveryPrime s ho, Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hj]
  simp only [map_sum, map_mul]

theorem planeKoszulCycle_mem_planeKoszulCombinations_atEveryPrime (ho : s.OnP) (r l : Fin M.R) : planeKoszulCycleAtEveryPrime s r l ∈ planeKoszulCombinationsAtEveryPrime s := by
  refine ⟨fun i k => if i = r then if k = l then 1 else 0 else 0, ?_⟩
  rw [planeKoszulCycle_eq_iwasawaToPlane_koszul_atEveryPrime s ho]
  simp [ite_smul, ite_apply]

theorem Z_d_atEveryPrime (ho : s.OnP) {η : Fin M.R → IteratedPowerSeries s.G.CC} (hη : η ∈ planeKoszulCombinationsAtEveryPrime s) : dP s.β s.γ s.δ η = 0 := by
  obtain ⟨a, rfl⟩ := exists_eq_sum_of_mem_planeKoszulCombinations_atEveryPrime s ho hη
  rw [dP_sum_smul]
  exact Finset.sum_eq_zero fun q _ => by rw [planeKoszulCycleAtEveryPrime, dP_kos, mul_zero]
variable {la : s.G.CC} (hl : s.onP (OpenSubgroupModule.lg p M.lam) = kC la * PowerSeries.C PowerSeries.X)
include hl

theorem ThP_Tc_eq_ThP_add_smul_atEveryPrime (v : Fin M.R → IteratedPowerSeries s.G.CC) :
    ThP s.CorrectedPlaneSenMatrix v = ThP s.T v + (kC la * PowerSeries.C PowerSeries.X : IteratedPowerSeries s.G.CC) • v := by
  rw [ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.CorrectedPlaneSenMatrix, ThP_add, hl]

theorem Tc_map_res0_atEveryPrime (ho : s.OnP) : s.CorrectedPlaneSenMatrix.map restrictYZero = z.T0.map (PowerSeries.map s.φ) := by
  rw [← senMatrix_map_res_zero_atEveryPrime s ho, ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.CorrectedPlaneSenMatrix, hl]
  ext1 i j
  have e : restrictYZero (kC la * PowerSeries.C PowerSeries.X : IteratedPowerSeries s.G.CC) = 0 := by simp [restrictYZero]
  simp only [Matrix.map_apply, Matrix.add_apply, map_add, diagonal_apply, apply_ite restrictYZero, e, map_zero, ite_self,
    add_zero]

theorem U_mul_Tc_map_eq_atEveryPrime (ho : s.OnP) (σ : s.Γ) (hσ : s.O.res σ ∈ s.H1) (hla : σ • la = la) :
    (s.U (s.O.res σ)).map s.iwasawaToPlane * s.CorrectedPlaneSenMatrix.map (s.a2 σ) =
      ((s.U (s.O.res σ)).map s.iwasawaToPlane).map PlaneEulerOperator + s.CorrectedPlaneSenMatrix * (s.U (s.O.res σ)).map s.iwasawaToPlane := by
  have e : s.a2 σ (kC la * PowerSeries.C PowerSeries.X) = kC la * PowerSeries.C PowerSeries.X := act2_kC_mul_C_X _ _ hla
  rw [ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.CorrectedPlaneSenMatrix, hl, Matrix.map_add _ (map_add _), mul_add, add_mul, cocycle_mul_senMatrix_map_action_atEveryPrime s ho σ hσ, ← add_assoc (Matrix.map _ PlaneEulerOperator),
    diagonal_map (map_zero _), e]
  congr 1
  ext1 i j
  rw [mul_diagonal, diagonal_mul, mul_comm]

theorem Tc_entry_A_of_T_entry_A_atEveryPrime (H : Subgroup s.Γ) (b : s.IsPlaneBase H) (n : ℕ) (hla : la ∈ s.G.FF)
    (hT : ∀ i j, (s.pb H b).A n s.G.FF (s.T i j)) (i j : Fin M.R) : (s.pb H b).A n s.G.FF (s.CorrectedPlaneSenMatrix i j) := by
  rw [ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.CorrectedPlaneSenMatrix, hl, Matrix.add_apply, diagonal_apply]
  refine (s.pb H b).lp_A_add le_rfl (hT i j) ?_
  split_ifs
  exacts [A_y_atEveryPrime (s.pb H b) n hla, (s.pb H b).lp_A_zero]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
