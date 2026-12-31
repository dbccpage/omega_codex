import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.LevelDifferentialEquation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.OneVariableEquation

namespace AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

section
variable {K : Type} [NontriviallyNormedField K] [CharZero K] {B : Type} {R : ℕ} {β γ : B → K} {δ : Fin R → B}
  {T Bm : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)} {y : K}

theorem fr_d_smul (c : IteratedPowerSeries K) (v : Fin R → IteratedPowerSeries K) : dP β γ δ (c • v) = c * dP β γ δ v := by
  simp [dP, Finset.mul_sum, mul_assoc]
theorem fr_d_add (v w : Fin R → IteratedPowerSeries K) : dP β γ δ (v + w) = dP β γ δ v + dP β γ δ w := by
  simp [dP, Finset.sum_add_distrib, add_mul]
theorem fr_d_zero : dP β γ δ (0 : Fin R → IteratedPowerSeries K) = 0 := by simp [dP]
theorem fr_d_sum {ι : Type} (s : Finset ι) (c : ι → IteratedPowerSeries K) (v : ι → Fin R → IteratedPowerSeries K) :
    dP β γ δ (∑ j ∈ s, c j • v j) = ∑ j ∈ s, c j * dP β γ δ (v j) := by
  simp only [dP, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact Finset.sum_comm
theorem fr_b_left {ι : Type} (s : Finset ι) (c : ι → IteratedPowerSeries K) (v : ι → Fin R → IteratedPowerSeries K) (w : Fin R → IteratedPowerSeries K) :
    bP Bm (∑ j ∈ s, c j • v j) w = ∑ j ∈ s, c j * bP Bm (v j) w := by
  simp [bP, sum_dotProduct]
theorem fr_b_smul (c : IteratedPowerSeries K) (v w : Fin R → IteratedPowerSeries K) : bP Bm v (c • w) = io2 c * bP Bm v w := by
  have : (fun r => io2 ((c • w) r)) = io2 c • fun r => io2 (w r) := by ext1 r; simp
  rw [bP, this, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, bP]
theorem fr_b_add (v w w' : Fin R → IteratedPowerSeries K) : bP Bm v (w + w') = bP Bm v w + bP Bm v w' := by
  have : (fun r => io2 ((w + w') r)) = (fun r => io2 (w r)) + fun r => io2 (w' r) := by ext1 r; simp
  rw [bP, this, Matrix.mulVec_add, dotProduct_add, bP, bP]
theorem fr_b_right {ι : Type} (s : Finset ι) (c : ι → IteratedPowerSeries K) (v : ι → Fin R → IteratedPowerSeries K) (w : Fin R → IteratedPowerSeries K) :
    bP Bm w (∑ j ∈ s, c j • v j) = ∑ j ∈ s, io2 (c j) * bP Bm w (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fr_b_smul (Bm := Bm) 0 w 0
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fr_b_add, fr_b_smul, ih]
theorem fr_Th_C (c : PowerSeries K) (v : Fin R → IteratedPowerSeries K) (i : Fin R) :
    ThP T ((PowerSeries.C c : IteratedPowerSeries K) • v) i = PowerSeries.C c * ThP T v i := by
  simp only [ThP, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, planeEulerOperator_mul, eulerDerivation_C]; ring
theorem fr_eig_C {v : Fin R → IteratedPowerSeries K} (hv : IsThetaEigenvector T y v) (c : PowerSeries K) :
    IsThetaEigenvector T y ((PowerSeries.C c : IteratedPowerSeries K) • v) := fun i => by
  rw [fr_Th_C, hv i, Pi.smul_apply, smul_eq_mul]; ring
theorem fr_eig_div {v : Fin R → IteratedPowerSeries K} {c : PowerSeries K} (hc : c ≠ 0)
    (hv : IsThetaEigenvector T y ((PowerSeries.C c : IteratedPowerSeries K) • v)) : IsThetaEigenvector T y v := fun i => by
  have := hv i
  rw [fr_Th_C, Pi.smul_apply, smul_eq_mul, mul_left_comm] at this
  exact mul_left_cancel₀ ((map_ne_zero_iff _ PowerSeries.C_injective).2 hc) this
theorem fr_eig_add {v w : Fin R → IteratedPowerSeries K} (hv : IsThetaEigenvector T y v) (hw : IsThetaEigenvector T y w) : IsThetaEigenvector T y (v + w) := fun i => by
  have h1 := hv i; have h2 := hw i
  simp only [ThP, Matrix.mulVec_add, Pi.add_apply, planeEulerOperator_add] at h1 h2 ⊢
  linear_combination h1 + h2
theorem fr_eig_zero : IsThetaEigenvector T y 0 := fun i => by simp [ThP, PlaneEulerOperator]
theorem fr_eig_Th {v : Fin R → IteratedPowerSeries K} (hv : IsThetaEigenvector T y v) : ThP T v = (1 + kC y * PowerSeries.X : IteratedPowerSeries K) • v :=
  funext hv
theorem fr_res_C (c : PowerSeries K) : restrictYZero (PowerSeries.C c : IteratedPowerSeries K) = PowerSeries.C (PowerSeries.constantCoeff c) := by
  simp [restrictYZero]
theorem fr_res_X : restrictYZero (PowerSeries.X : IteratedPowerSeries K) = PowerSeries.X := by simp [restrictYZero]
theorem restrictYZero_planeConst (c : K) : restrictYZero (kC c) = PowerSeries.C c := by simp [restrictYZero, kC]
theorem fr_res_eig {v : Fin R → IteratedPowerSeries K} (hv : IsThetaEigenvector T y v) (i : Fin R) :
    ThetaConnection (T.map restrictYZero) (fun r => restrictYZero (v r)) i = (1 + PowerSeries.C y * PowerSeries.X) * restrictYZero (v i) := by
  have := congrArg restrictYZero (hv i)
  rw [ThP, map_add, restrictYZero_planeEulerOperator, RingHom.map_mulVec, map_mul, map_add, map_mul, map_one, restrictYZero_planeConst, fr_res_X] at this
  exact this
end

end
end AbsoluteGrothendieck.ConstantClassPlane.Free
