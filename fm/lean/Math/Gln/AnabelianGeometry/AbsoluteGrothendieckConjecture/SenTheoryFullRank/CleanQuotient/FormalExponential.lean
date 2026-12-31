import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.FamilyTaylorMaps.Defs
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U.Ty

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenFunctionGaussPoints.U AbsoluteGrothendieck.SenFunctionGaussPoints.U.S1

noncomputable section

section Formal

variable {σ K : Type} [Field K] [CharZero K]

theorem cleanQuotient_lemma2 {φ : MvPowerSeries σ K} (hφ : constantCoeff φ = 0)
    {e : σ →₀ ℕ} {d : ℕ} (h : e.degree < d) : coeff e (φ ^ d) = 0 := by
  apply coeff_of_lt_order
  exact lt_of_lt_of_le (by exact_mod_cast h) (le_order_pow_of_constantCoeff_eq_zero d hφ)

theorem cleanQuotient_lemma9 (i : σ) (f : PowerSeries K) {a : MvPowerSeries σ K}
    (ha : constantCoeff a = 0) :
    pderiv (R := K) i (PowerSeries.subst a f) =
      PowerSeries.subst a (CompatibilityTheory.PowerSeries.derivative K f) * pderiv (R := K) i a := by
  classical
  have hs : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha
  ext e
  have hpoly : ∀ q : Polynomial K, pderiv (R := K) i (PowerSeries.subst a (q : PowerSeries K)) =
      PowerSeries.subst a (CompatibilityTheory.PowerSeries.derivative K (q : PowerSeries K)) * pderiv (R := K) i a := by
    intro q
    rw [PowerSeries.subst_coe hs, PowerSeries.derivative_coe, PowerSeries.subst_coe hs,
      Derivation.comp_aeval_eq, smul_eq_mul]
  have h1 : coeff (e + Finsupp.single i 1) (PowerSeries.subst a f) =
      coeff (e + Finsupp.single i 1)
        (PowerSeries.subst a (PowerSeries.trunc (e.degree + 2) f : PowerSeries K)) := by
    rw [PowerSeries.coeff_subst hs, PowerSeries.coeff_subst hs]
    refine finsum_congr fun d => ?_
    by_cases hd : d < e.degree + 2
    · rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hd]
    · have h0 : coeff (e + Finsupp.single i 1) (a ^ d) = 0 := by
        apply cleanQuotient_lemma2 ha
        rw [map_add, Finsupp.degree_single]
        omega
      rw [h0, smul_zero, smul_zero]
  rw [coeff_pderiv, h1, ← coeff_pderiv, hpoly, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun JL hJL => ?_
  congr 1
  rw [PowerSeries.coeff_subst hs, PowerSeries.coeff_subst hs]
  refine finsum_congr fun d => ?_
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
  by_cases hd : d + 1 < e.degree + 2
  · rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hd]
  · have hJ : JL.1.degree ≤ e.degree := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hJL
      rw [← hJL, map_add]
      omega
    have h0 : coeff JL.1 (a ^ d) = 0 := cleanQuotient_lemma2 ha (by omega)
    rw [h0, smul_zero, smul_zero]

theorem cleanQuotient_lemma5 (φ : MvPowerSeries σ K) :
    formalExp φ = PowerSeries.subst φ (PowerSeries.exp K) := rfl

theorem cleanQuotient_lemma7 (i : σ) {φ : MvPowerSeries σ K} (hφ : constantCoeff φ = 0) :
    pderiv (R := K) i (formalExp φ) = formalExp φ * pderiv (R := K) i φ := by
  rw [cleanQuotient_lemma5, cleanQuotient_lemma9 i _ hφ, PowerSeries.derivative_exp]

theorem cleanQuotient_lemma4 {φ : MvPowerSeries σ K} (hφ : constantCoeff φ = 0) :
    constantCoeff (formalExp φ) = 1 := by
  rw [cleanQuotient_lemma5, PowerSeries.constantCoeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hφ),
    finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_exp]
  · intro d hd
    rw [map_pow, hφ, zero_pow hd, smul_zero]

theorem cleanQuotient_lemma8 : formalExp (0 : MvPowerSeries σ K) = 1 := by
  apply pderiv.ext
  · intro i
    rw [cleanQuotient_lemma7 i (map_zero _), map_zero, mul_zero, pderiv_one]
  · rw [cleanQuotient_lemma4 (map_zero _), map_one]

theorem cleanQuotient_lemma6 {φ : MvPowerSeries σ K} (hφ : constantCoeff φ = 0) :
    formalExp φ * formalExp (-φ) = 1 := by
  have hn : constantCoeff (-φ) = 0 := by rw [map_neg, hφ, neg_zero]
  apply pderiv.ext
  · intro i
    rw [Derivation.leibniz, cleanQuotient_lemma7 i hφ, cleanQuotient_lemma7 i hn, map_neg, pderiv_one,
      smul_eq_mul, smul_eq_mul]
    ring
  · rw [map_mul, cleanQuotient_lemma4 hφ, cleanQuotient_lemma4 hn, map_one, mul_one]

theorem cleanQuotient_lemma3 {φ ψ : MvPowerSeries σ K} (hφ : constantCoeff φ = 0)
    (hψ : constantCoeff ψ = 0) : formalExp (φ + ψ) = formalExp φ * formalExp ψ := by
  have hs : constantCoeff (φ + ψ) = 0 := by rw [map_add, hφ, hψ, add_zero]
  have hnφ : constantCoeff (-φ) = 0 := by rw [map_neg, hφ, neg_zero]
  have hnψ : constantCoeff (-ψ) = 0 := by rw [map_neg, hψ, neg_zero]
  have key : formalExp (φ + ψ) * formalExp (-φ) * formalExp (-ψ) = 1 := by
    apply pderiv.ext
    · intro i
      rw [Derivation.leibniz, Derivation.leibniz, cleanQuotient_lemma7 i hs, cleanQuotient_lemma7 i hnφ,
        cleanQuotient_lemma7 i hnψ, map_neg, map_neg, map_add, pderiv_one, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
      ring
    · rw [map_mul, map_mul, cleanQuotient_lemma4 hs, cleanQuotient_lemma4 hnφ, cleanQuotient_lemma4 hnψ,
        map_one, mul_one, mul_one]
  calc formalExp (φ + ψ)
      = formalExp (φ + ψ) * (formalExp φ * formalExp (-φ)) *
          (formalExp ψ * formalExp (-ψ)) := by
        rw [cleanQuotient_lemma6 hφ, cleanQuotient_lemma6 hψ, mul_one, mul_one]
    _ = (formalExp (φ + ψ) * formalExp (-φ) * formalExp (-ψ)) *
          (formalExp φ * formalExp ψ) := by ring
    _ = formalExp φ * formalExp ψ := by rw [key, one_mul]

end Formal

section Tate

variable (p : ℕ) [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CharZero K] [CompleteSpace K] (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) {σ : Type} [Fintype σ]
  [DecidableEq σ] {r : σ → ℝ} [posPolyradius r]

include hp in
theorem cleanQuotient_lemma1 (z : polyradiusTateAlgebra₂ K σ r) (hz : ‖z‖ < expConvergenceRadius p)
    (hz0 : constantCoeff z.val = 0) :
    (tateAlgebrasDef1 (K := K) z).val = formalExp z.val := by
  have hs : PowerSeries.HasSubst z.val := PowerSeries.HasSubst.of_constantCoeff_zero hz0
  ext I
  have hf : ∀ k : ℕ, coeff I ((((k.factorial : K)⁻¹) • z ^ k : polyradiusTateAlgebra₂ K σ r)).val =
      PowerSeries.coeff k (PowerSeries.exp K) • coeff I (z.val ^ k) := by
    intro k
    rw [Algebra.smul_def, polyradiusTateAlgebra₂.algebraMap_eq, polyradiusTateAlgebra₂.val_mul, polyradiusTateAlgebra₂.val_C,
      polyradiusTateAlgebra_val_pow, coeff_C_mul, PowerSeries.coeff_exp, smul_eq_mul]
    congr 1
    simp
  unfold tateAlgebrasDef1
  rw [polyradiusTateAlgebra_coeff_tsum (tateAlgebras_lemma10 p hp z hz), tsum_congr hf, cleanQuotient_lemma5,
    PowerSeries.coeff_subst hs, tsum_eq_finsum (PowerSeries.coeff_subst_finite hs _ I)]

end Tate

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U.Ty
