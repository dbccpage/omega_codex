import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.MultiplicationMatrices.MatrixGaussNorm

namespace AbsoluteGrothendieck.W72.Mult
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

theorem mp_div (p : ℕ) [Fact p.Prime] (l : ℕ) : ∃ Q : Polynomial ℤ,
    (Polynomial.X - 1) ^ (p ^ l) = Polynomial.X ^ (p ^ l) - 1 + Polynomial.C (p : ℤ) * Q := by
  have hD : (Polynomial.X - 1 : Polynomial ℤ) ^ (p ^ l) - (Polynomial.X ^ (p ^ l) - 1) ∈
      RingHom.ker (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) := by
    rw [RingHom.mem_ker]
    simp only [map_sub, map_pow, Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_one]
    rw [sub_pow_char_pow, one_pow, sub_self]
  rw [Polynomial.ker_mapRingHom, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton] at hD
  obtain ⟨Q, hQ⟩ := hD
  exact ⟨Q, by linear_combination hQ⟩

theorem mp_ring (p : ℕ) [Fact p.Prime] {A : Type*} [Ring A] (M : A) (l : ℕ) : ∃ Q : Polynomial ℤ,
    (M - 1) ^ (p ^ l) = M ^ (p ^ l) - 1 + (p : ℤ) • ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j • M ^ j := by
  obtain ⟨Q, hQ⟩ := mp_div p l
  refine ⟨Q, ?_⟩
  have := congrArg (Polynomial.aeval M) hQ
  rw [← Polynomial.aeval_eq_sum_range, zsmul_eq_mul]
  simpa using this

section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {n : ℕ} {r c : ℝ}

theorem mp_bd_zsmul (z : ℤ) {g : PowerSeries CC} (h : Bd r c g) : Bd r (‖(z : CC)‖ * c) (z • g) := fun k => by
  rw [map_zsmul, zsmul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h k) (norm_nonneg _)

theorem matrixBound_zsmul (z : ℤ) {m : Matrix (Fin n) (Fin n) (PowerSeries CC)} (h : MatrixGaussNormLe r c m) :
    MatrixGaussNormLe r (‖(z : CC)‖ * c) (z • m) := fun a b => by
  rw [Matrix.smul_apply]; exact mp_bd_zsmul z (h a b)

theorem matrixBound_sum (hr : 0 ≤ r) (hc : 0 ≤ c) {ι : Type*} (s : Finset ι)
    (u : ι → Matrix (Fin n) (Fin n) (PowerSeries CC)) (h : ∀ i ∈ s, MatrixGaussNormLe r c (u i)) : MatrixGaussNormLe r c (∑ i ∈ s, u i) :=
  fun a b => by
    rw [Matrix.sum_apply]; exact bd_sum hr hc s _ fun i hi => h i hi a b

theorem matrixBound_intPolynomial_eval (hr : 0 ≤ r) {m : Matrix (Fin n) (Fin n) (PowerSeries CC)} (h : MatrixGaussNormLe r 1 m)
    (Q : Polynomial ℤ) : MatrixGaussNormLe r 1 (∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j • m ^ j) := by
  refine matrixBound_sum hr zero_le_one _ _ fun j _ => ?_
  refine matrixBound_mono (matrixBound_zsmul _ (by simpa using matrixBound_pow₂ hr zero_le_one h j)) ?_
  simpa using IsUltrametricDist.norm_intCast_le_one CC (Q.coeff j)
end

end
end AbsoluteGrothendieck.W72.Mult
