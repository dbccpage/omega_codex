import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.CurveIntegrality.IntegralValuedPolynomials
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.UltrametricPolydiscs

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

def cl_line {τ : Type} (y : τ → K) : τ → PowerSeries K :=
  fun t => PowerSeries.C (y t) * PowerSeries.X

theorem cl_line_const {τ : Type} (y : τ → K) (t : τ) :
    MvPowerSeries.constantCoeff (cl_line y t) = 0 := by
  rw [cl_line, map_mul]
  exact mul_eq_zero_of_right _ (MvPowerSeries.constantCoeff_X ())

def cl_T (τ : Type) [Fintype τ] (n : ℕ) : Finset (τ →₀ ℕ) := by
  classical exact ((Fintype.piFinset fun _ : τ => Finset.range (n + 1)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding).filter fun I => I.degree = n

theorem cl_mem_T {τ : Type} [Fintype τ] {n : ℕ} {I : τ →₀ ℕ} : I ∈ cl_T τ n ↔ I.degree = n := by
  classical
  rw [cl_T, Finset.mem_filter, Finset.mem_map_equiv, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun t => ?_, h⟩⟩
  simp only [Equiv.symm_symm, Finsupp.equivFunOnFinite_apply, Finset.mem_range]
  refine Nat.lt_succ_of_le ?_
  rw [← h, Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)

theorem cl_coeff_line {τ : Type} [Fintype τ] (y : τ → K) (f : MvPowerSeries τ K) (n : ℕ) :
    PowerSeries.coeff n (MvPowerSeries.subst (cl_line y) f) =
      MvPolynomial.eval y (∑ I ∈ cl_T τ n, MvPolynomial.monomial I (MvPowerSeries.coeff I f)) := by
  classical
  have ha : MvPowerSeries.HasSubst (cl_line y) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (cl_line_const y)
  have hprod : ∀ d : τ →₀ ℕ, (d.prod fun t e => cl_line y t ^ e) =
      PowerSeries.C (∏ t, y t ^ d t) * PowerSeries.X ^ d.degree := by
    intro d
    rw [Finsupp.prod_fintype _ _ (fun t => pow_zero _), Finsupp.degree_eq_sum, map_prod,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [cl_line, mul_pow, map_pow]
  have h1 : PowerSeries.coeff n (MvPowerSeries.subst (cl_line y) f) =
      ∑ᶠ d : τ →₀ ℕ, MvPowerSeries.coeff d f •
        PowerSeries.coeff n (d.prod fun t e => cl_line y t ^ e) :=
    MvPowerSeries.coeff_subst ha f (Finsupp.single () n)
  rw [h1, finsum_eq_sum_of_support_subset _ (s := cl_T τ n), map_sum]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [hprod, PowerSeries.coeff_C_mul_X_pow, if_pos (cl_mem_T.mp hd).symm,
      MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun t => pow_zero _), smul_eq_mul]
  · intro d hd
    rw [Function.mem_support, hprod, PowerSeries.coeff_C_mul_X_pow] at hd
    rw [Finset.mem_coe, cl_mem_T]
    by_contra hne
    exact hd (by rw [if_neg fun h => hne h.symm, smul_zero])

theorem cl_int_of_lines [IsAlgClosed K] {τ : Type} [Fintype τ] (f : MvPowerSeries τ K)
    (hf : ∀ y : τ → K, (∀ t, ‖y t‖ ≤ 1) → HasIntegralCoeffs₄ (MvPowerSeries.subst (cl_line y) f)) :
    HasIntegralCoeffs₃ f := by
  classical
  intro I
  have h := cl_poly_int (∑ J ∈ cl_T τ I.degree, MvPolynomial.monomial J (MvPowerSeries.coeff J f))
    (fun y hy => by rw [← cl_coeff_line]; exact hf y hy _) I
  rwa [CompatibilityTheory.MvPolynomial.coeff_sum, Finset.sum_eq_single I, CompatibilityTheory.MvPolynomial.coeff_monomial,
    if_pos rfl] at h
  · intro J _ hJ
    rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg hJ]
  · intro hI
    exact absurd (cl_mem_T.mpr rfl) hI

end

end AbsoluteGrothendieck.TiltCurvesLeaf
