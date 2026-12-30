import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.MultiplicationMatrices.TranslationMatrix

namespace AbsoluteGrothendieck.W72.Mult
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

theorem inv_pow_div_le_mul_pow₂ {p : ℕ} [Fact p.Prime] {R : ℝ} {q : ℕ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hq : 0 < q)
    (hRq : (p : ℝ)⁻¹ ≤ R ^ q) (k : ℕ) : ((p : ℝ)⁻¹) ^ (k / q) ≤ p * R ^ k := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : R ^ (q * (k / q + 1)) ≤ R ^ k :=
    pow_le_pow_of_le_one hR0 hR1 (Nat.lt_mul_div_succ k hq).le
  have h2 : ((p : ℝ)⁻¹) ^ (k / q + 1) ≤ R ^ (q * (k / q + 1)) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hRq _
  have h3 : (p : ℝ) * ((p : ℝ)⁻¹) ^ (k / q + 1) = ((p : ℝ)⁻¹) ^ (k / q) := by
    rw [pow_succ, ← mul_assoc, mul_comm (p : ℝ), mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
  rw [← h3]
  exact mul_le_mul_of_nonneg_left (h2.trans h1) hp.le

section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] [IsUltrametricDist CC] {p h n : ℕ} [Fact p.Prime]
  {ξ : Fin n → Fin h → ℤ_[p]} {π : Fin h → Fin n → Fin n} {r : ℝ}

theorem MB_translationMatrix_sub_one_pow (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (hr : 0 < r) {β : (Fin h → ℤ_[p]) → CC}
    (hadd : ∀ x y, β (x + y) = β x + β y) (hes : ∀ y : CC, r * ‖y‖ < expConvergenceRadius p → Conv r (es y))
    (hind : ∀ g : Fin n → PowerSeries CC, (∀ i, Conv r (g i)) → ∑ i, es (β (ξ i)) * g i = 0 → g = 0)
    (i : Fin h) (hb : ∀ b, r * ‖β (translateSubRepresentative ξ π i b)‖ < expConvergenceRadius p) (l : ℕ)
    (hy : r * ‖((p ^ l : ℕ) : CC) * β (Pi.single i 1)‖ ≤ expConvergenceRadius p / p) :
    MatrixGaussNormLe r (p : ℝ)⁻¹ ((expMulMatrix ξ π β i - 1) ^ (p ^ l)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hom := generation_expConvergenceRadius_pos p
  have hy' : r * ‖((p ^ l : ℕ) : CC) * β (Pi.single i 1)‖ < expConvergenceRadius p :=
    hy.trans_lt (div_lt_self hom hp1)
  obtain ⟨Q, hQ⟩ := mp_ring p (expMulMatrix ξ π β i) l
  have hMB : MatrixGaussNormLe r 1 (expMulMatrix ξ π β i) := MB_one_translationMatrix hp hr.le i fun b => (hb b).le
  have hM : expMulMatrix ξ π β i ^ (p ^ l) = Matrix.diagonal fun _ => es (((p ^ l : ℕ) : CC) * β (Pi.single i 1)) := by
    refine isMultiplicationMatrix_unique hr.le hind ?_ (isMultiplicationMatrix_diagonal_exp _) (mc_pow hr.le (matrixConvergesOn_expMulMatrix hes i hb) _) ?_
    · rw [← es_pow_eq_es_mul]; exact isMultiplicationMatrix_pow (isMultiplicationMatrix_expMulMatrix hadd i) _
    · intro a b
      rw [Matrix.diagonal_apply]
      split_ifs
      · exact hes _ hy'
      · exact conv_zero
  rw [hQ, hM]
  refine matrixBound_add₂ hr.le ?_ ?_
  · intro a b
    rw [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs
    · refine bd_mono (es1_bd hp hr.le hy'.le) ?_
      rw [div_le_iff₀ hom]
      calc _ ≤ expConvergenceRadius p / p := hy
        _ = (p : ℝ)⁻¹ * expConvergenceRadius p := by ring
    · simpa using bd_zero (r := r) (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
  · have := matrixBound_zsmul (p : ℤ) (matrixBound_intPolynomial_eval hr.le hMB Q)
    rw [Int.cast_natCast, hp, mul_one] at this
    exact this

theorem MB_pow_of_MB_pow_inv (hr : 0 ≤ r) {N : Matrix (Fin n) (Fin n) (PowerSeries CC)} {q : ℕ} {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hq : 0 < q) (hRq : (p : ℝ)⁻¹ ≤ R ^ q) (h1 : MatrixGaussNormLe r 1 N) (hN : MatrixGaussNormLe r (p : ℝ)⁻¹ (N ^ q)) (k : ℕ) :
    MatrixGaussNormLe r (p * R ^ k) (N ^ k) := by
  have e : N ^ k = (N ^ q) ^ (k / q) * N ^ (k % q) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [e]
  have := matrixBound_mul₂ hr (pow_nonneg (by positivity) _) (pow_nonneg zero_le_one _)
    (matrixBound_pow₂ hr (by positivity) hN (k / q)) (matrixBound_pow₂ hr zero_le_one h1 (k % q))
  rw [one_pow, mul_one] at this
  exact matrixBound_mono this (inv_pow_div_le_mul_pow₂ hR0 hR1 hq hRq k)
end

end
end AbsoluteGrothendieck.W72.Mult
