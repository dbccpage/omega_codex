import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.TorusIntegral.ExponentIdentity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.ReductionTorusIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.TorusIntegralRootProduct (T P rt' P_step prod_rootCoordinate_eq P_top T_P T_mul)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem measurableSet_Rd (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) [AdeleTopologyProperties k] (C : ℝ) (p : ℕ) :
    MeasurableSet {t : Fin n → (Ad k)ˣ | Rd k n C p t} := by
  have : {t : Fin n → (Ad k)ˣ | Rd k n C p t} = ⋂ j : Fin n, {t | j.val < p →
      (t j * zr k (-((∑ i with i ≤ j, ln (t i)) / (j.val + 1)))).val ∈ box C} := by
    ext t; simp [Rd]
  rw [this]
  refine MeasurableSet.iInter fun j => ?_
  by_cases hj : j.val < p
  · simp only [hj, true_implies]
    have hc : Continuous fun t : Fin n → (Ad k)ˣ => (t j * zr k (-((∑ i with i ≤ j, ln (t i)) / (j.val + 1)))).val :=
      Units.continuous_val.comp ((continuous_apply j).mul (hl.zr'.1.comp
        ((continuous_finsetSum _ fun i _ => hl.cont.comp (continuous_apply i)).div_const _).neg))
    exact hc.measurable (box_meas hb C)
  · simp [hj]

theorem continuous_weightedCoordinateSum (hl : IdeleLogNormProperties k) (p : ℕ) : Continuous fun u : Fin n → (Ad k)ˣ => WeightedCoordinateSum p n (torusLogNorm u) := by
  unfold WeightedCoordinateSum
  have h1 : Continuous fun u : Fin n → (Ad k)ˣ => ∑ j ∈ Ico 1 p, torusLogNorm u j / (j : ℝ) :=
    continuous_finsetSum (Ico 1 p) fun j _ => (continuous_torusLogNorm hl j).div_const (j : ℝ)
  have h2 : Continuous fun u : Fin n → (Ad k)ˣ => ∑ j ∈ Ico p n, (∑ i ∈ Ico p (j + 1), (1 : ℝ)) * torusLogNorm u j :=
    continuous_finsetSum (Ico p n) fun j _ => continuous_const.mul (continuous_torusLogNorm hl j)
  exact (continuous_const.mul h1).add h2

theorem weightedCoordinateSum_congr {p : ℕ} (hp : 0 < p) (u v : ℕ → ℝ) (h : ∀ j, 1 ≤ j → u j = v j) : WeightedCoordinateSum p n u = WeightedCoordinateSum p n v := by
  have e1 : ∑ j ∈ Ico 1 p, u j / j = ∑ j ∈ Ico 1 p, v j / j :=
    sum_congr rfl fun j hj => by simp at hj; rw [h j hj.1]
  have e2 : ∑ j ∈ Ico p n, (∑ i ∈ Ico p (j + 1), (1 : ℝ)) * u j = ∑ j ∈ Ico p n, (∑ i ∈ Ico p (j + 1), (1 : ℝ)) * v j :=
    sum_congr rfl fun j hj => by simp at hj; rw [h j (by omega)]
  unfold WeightedCoordinateSum; rw [e1, e2]

variable (k) in
def cH (hl : IdeleLogNormProperties k) [AdeleTopologyProperties k] (p n : ℕ) : ℝ≥0 :=
  Measure.haarScalarFactor ((Measure.pi (fun _ : Fin n => (Measure.haar : Measure (Ad k)ˣ))).map (torusCoordinateEquiv k hl p (n := n)))
    (Measure.pi (fun _ : Fin n => (Measure.haar : Measure (Ad k)ˣ)))

theorem chg (hl : IdeleLogNormProperties k) [AdeleTopologyProperties k] (p : ℕ) (G : (Fin n → (Ad k)ˣ) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ t, G (fw k p t) ∂Measure.pi (fun _ : Fin n => (Measure.haar : Measure (Ad k)ˣ)) =
      cH k hl p n * ∫⁻ u, G u ∂Measure.pi (fun _ : Fin n => (Measure.haar : Measure (Ad k)ˣ)) := by
  set ν := Measure.pi (fun _ : Fin n => (Measure.haar : Measure (Ad k)ˣ))
  have h1 : ∫⁻ t, G (fw k p t) ∂ν = ∫⁻ u, G u ∂(ν.map (torusCoordinateEquiv k hl p (n := n))) :=
    (lintegral_map hG (torusCoordinateEquiv k hl p (n := n)).continuous.measurable).symm
  rw [h1]
  conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul (ν.map (torusCoordinateEquiv k hl p (n := n))) ν]
  rw [lintegral_smul_measure]
  rfl

end GeneralLinearForms.Proofs₂.ReductionTorusIntegral
