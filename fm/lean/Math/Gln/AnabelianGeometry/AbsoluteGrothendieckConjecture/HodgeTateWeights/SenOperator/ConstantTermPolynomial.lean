import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SenOperator.ValuesNotProportional
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SenOperator.ConstantTermRepresentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.Basic

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator

open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.L0 Polynomial Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cc_onS {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ} (io : ℂ_[p] →+* CC)
    (β : (Fin h → ℤ_[p]) → CC) (f : padicComplexPowerSeries p h) :
    PowerSeries.constantCoeff (onS io β f) = io (MvPowerSeries.constantCoeff f) := by
  have h0 : ∀ i : Fin h, MvPowerSeries.constantCoeff (es (β (Pi.single i 1)) - 1 : PowerSeries CC) = 0 :=
    fun i => by
      show PowerSeries.constantCoeff (es _ - 1) = 0
      rw [map_sub, AbsoluteGrothendieck.W71.Ch.eigensection_constantCoeff_es, map_one, sub_self]
  show MvPowerSeries.constantCoeff (MvPowerSeries.subst _ (MvPowerSeries.map io f)) = _
  rw [constantCoeff_subst_of_constantCoeff_zero₄ (MvPowerSeries.hasSubst_of_constantCoeff_zero h0) h0, MvPowerSeries.constantCoeff_map]

theorem aeval_map_integerWeightPolynomial {n R : ℕ} (G : GaussField₂ p n) (Θ : Matrix (Fin R) (Fin R) ℂ_[p]) (J : ℕ) :
    aeval (Θ.map G.io) (CurveHodgeTateWeights.IntegerWeightPolynomial G.CC J) = (aeval Θ (CurveHodgeTateWeights.IntegerWeightPolynomial ℂ_[p] J)).map G.io := by
  have hP : CurveHodgeTateWeights.IntegerWeightPolynomial G.CC J = (CurveHodgeTateWeights.IntegerWeightPolynomial ℂ_[p] J).map G.io := by
    simp [CurveHodgeTateWeights.IntegerWeightPolynomial, Polynomial.map_prod]
  have hc : (algebraMap G.CC (Matrix (Fin R) (Fin R) G.CC)).comp G.io =
      G.io.mapMatrix.comp (algebraMap ℂ_[p] (Matrix (Fin R) (Fin R) ℂ_[p])) := by
    refine RingHom.ext fun a => Matrix.ext fun i j => ?_
    simp [Matrix.algebraMap_matrix_apply, apply_ite G.io]
  rw [hP, aeval_def, aeval_def, Polynomial.eval₂_map, hc]
  exact (Polynomial.hom_eval₂ _ _ _ _).symm

variable {X : R.Ctx p} (M : CurveHodgeTateWeights.WeightOneQuotientModule X)

theorem aeval_constantTerm_integerWeightPolynomial_eq_zero (G : GaussField₂ p (M.d + 1)) (J : ℕ) (hd : 1 ≤ M.d)
    (hP : ∀ a : Fin M.R → G.CC, ∑ i, a i * M.β G (M.δ i) = 0 →
      (aeval ((M.RestrictedSenMatrix G).map PowerSeries.constantCoeff) (CurveHodgeTateWeights.IntegerWeightPolynomial G.CC J)) *ᵥ a = 0) :
    aeval (Matrix.of fun i j => MvPowerSeries.constantCoeff (M.T i j)) (CurveHodgeTateWeights.IntegerWeightPolynomial ℂ_[p] J) = 0 := by
  set Θ0 : Matrix (Fin M.R) (Fin M.R) ℂ_[p] := Matrix.of fun i j => MvPowerSeries.constantCoeff (M.T i j)
  have hT : (M.RestrictedSenMatrix G).map PowerSeries.constantCoeff = Θ0.map G.io :=
    Matrix.ext fun i j => cc_onS G.io (M.β G) (M.T i j)
  set N := aeval Θ0 (CurveHodgeTateWeights.IntegerWeightPolynomial ℂ_[p] J)
  set b : Fin M.R → G.CC := fun i => M.β G (M.δ i)
  have hN : ∀ a : Fin M.R → G.CC, ∑ i, a i * b i = 0 → N.map G.io *ᵥ a = 0 := fun a ha => by
    rw [← aeval_map_integerWeightPolynomial, ← hT]
    exact hP a ha
  refine Matrix.ext fun k i => ?_
  show N k i = 0
  by_cases hb : ∀ l, b l = 0
  · have h1 := congrFun (hN (Pi.single i 1) (by simp [hb])) k
    rw [Matrix.mulVec_single] at h1
    simpa using h1
  push Not at hb
  obtain ⟨i0, hi0⟩ := hb
  have key : ∀ i, G.io (N k i) * b i0 = G.io (N k i0) * b i := by
    intro i
    have h1 := congrFun (hN (Pi.single i (b i0) - Pi.single i0 (b i)) (by
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring)) k
    rw [Matrix.mulVec_sub, Matrix.mulVec_single, Matrix.mulVec_single] at h1
    simp [sub_eq_zero] at h1
    rw [mul_comm, h1, mul_comm]
  by_cases hk : N k i0 = 0
  · have h1 := key i
    rw [hk, map_zero, zero_mul] at h1
    exact (map_eq_zero G.io).1 ((mul_eq_zero.1 h1).resolve_right hi0)
  · exfalso
    have h0 : G.io (N k i0) ≠ 0 := fun h => hk ((map_eq_zero G.io).1 h)
    refine values_not_proportional M G hd i0 (fun i => N k i / N k i0) hi0 fun i => ?_
    show b i = G.io (N k i / N k i0) * b i0
    rw [map_div₀, div_mul_eq_mul_div, eq_div_iff h0, key i]
    ring

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator
