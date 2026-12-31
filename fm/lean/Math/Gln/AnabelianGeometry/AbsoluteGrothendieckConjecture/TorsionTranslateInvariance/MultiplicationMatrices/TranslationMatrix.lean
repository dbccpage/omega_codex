import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.MultiplicationMatrices.MatrixInExponentialBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.MultiplicationMatrices.PolynomialBound

namespace AbsoluteGrothendieck.W72.Mult
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] [IsUltrametricDist CC] {p h n : ℕ} [Fact p.Prime]

theorem lin_apply_add {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC} (hL : Lin io β)
    (a b : Fin h → ℤ_[p]) : β (a + b) = β a + β b := by
  have := lin_apply_sub hL (a + b) b
  rw [add_sub_cancel_right] at this
  rw [this]; ring

theorem es_pow_eq_es_mul (y : CC) (k : ℕ) : es y ^ k = es ((k : CC) * y) := by
  induction k with
  | zero => simp [expSeries_zero₅]
  | succ k ih => rw [pow_succ, ih, ← expSeries_add₅]; congr 1; push_cast; ring

variable (ξ : Fin n → Fin h → ℤ_[p]) (π : Fin h → Fin n → Fin n)

def translateSubRepresentative (i : Fin h) (b : Fin n) : Fin h → ℤ_[p] := Pi.single i 1 + ξ b - ξ (π i b)

def expMulMatrix (β : (Fin h → ℤ_[p]) → CC) (i : Fin h) : Matrix (Fin n) (Fin n) (PowerSeries CC) :=
  Matrix.of fun a b => if a = π i b then es (β (translateSubRepresentative ξ π i b)) else 0

variable {ξ π}

theorem isMultiplicationMatrix_expMulMatrix {β : (Fin h → ℤ_[p]) → CC} (hadd : ∀ x y, β (x + y) = β x + β y) (i : Fin h) :
    IsMultiplicationMatrix (fun a => β (ξ a)) (es (β (Pi.single i 1))) (expMulMatrix ξ π β i) := fun b => by
  simp only [expMulMatrix, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← expSeries_add₅, ← expSeries_add₅, ← hadd, ← hadd, translateSubRepresentative]
  congr 2
  abel

theorem expMulMatrix_map_constantCoeff (β : (Fin h → ℤ_[p]) → CC) (i : Fin h) :
    (expMulMatrix ξ π β i).map PowerSeries.constantCoeff = Matrix.of fun a b => if a = π i b then (1 : CC) else 0 := by
  refine Matrix.ext fun a b => ?_
  simp only [expMulMatrix, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · exact exponentialBound_constantCoeff_es _
  · exact map_zero _

variable {r : ℝ}

theorem MB_one_translationMatrix (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (hr : 0 ≤ r) {β : (Fin h → ℤ_[p]) → CC} (i : Fin h)
    (hb : ∀ b, r * ‖β (translateSubRepresentative ξ π i b)‖ ≤ expConvergenceRadius p) : MatrixGaussNormLe r 1 (expMulMatrix ξ π β i) := fun a b => by
  simp only [expMulMatrix, Matrix.of_apply]
  split_ifs
  · exact bd_one_es_of_le_expConvergenceRadius hp hr (hb b)
  · exact bd_zero zero_le_one

theorem matrixConvergesOn_expMulMatrix (hes : ∀ y : CC, r * ‖y‖ < expConvergenceRadius p → Conv r (es y)) {β : (Fin h → ℤ_[p]) → CC}
    (i : Fin h) (hb : ∀ b, r * ‖β (translateSubRepresentative ξ π i b)‖ < expConvergenceRadius p) : MatrixConvergesOn r (expMulMatrix ξ π β i) := fun a b => by
  simp only [expMulMatrix, Matrix.of_apply]
  split_ifs
  · exact hes _ (hb b)
  · exact conv_zero

theorem MB_translationMatrix_sub (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (hr : 0 ≤ r) {β0 β1 : (Fin h → ℤ_[p]) → CC} {δ : ℝ}
    (i : Fin h) (hb : ∀ b, r * ‖β0 (translateSubRepresentative ξ π i b)‖ ≤ expConvergenceRadius p)
    (hd : ∀ b, r * ‖β1 (translateSubRepresentative ξ π i b) - β0 (translateSubRepresentative ξ π i b)‖ ≤ expConvergenceRadius p)
    (hδ : ∀ b, r * ‖β1 (translateSubRepresentative ξ π i b) - β0 (translateSubRepresentative ξ π i b)‖ / expConvergenceRadius p ≤ δ) (hδ0 : 0 ≤ δ) :
    MatrixGaussNormLe r δ (expMulMatrix ξ π β1 i - expMulMatrix ξ π β0 i) := fun a b => by
  simp only [expMulMatrix, Matrix.sub_apply, Matrix.of_apply]
  split_ifs
  · have e : es (β1 (translateSubRepresentative ξ π i b)) - es (β0 (translateSubRepresentative ξ π i b)) =
        es (β0 (translateSubRepresentative ξ π i b)) * (es (β1 (translateSubRepresentative ξ π i b) - β0 (translateSubRepresentative ξ π i b)) - 1) := by
      rw [mul_sub, ← expSeries_add₅, add_sub_cancel, mul_one]
    rw [e]
    have := bd_mul hr (bd_one_es_of_le_expConvergenceRadius hp hr (hb b)) (es1_bd hp hr (hd b))
    exact bd_mono this (by rw [one_mul]; exact hδ b)
  · simpa using bd_zero hδ0
end

end
end AbsoluteGrothendieck.W72.Mult
