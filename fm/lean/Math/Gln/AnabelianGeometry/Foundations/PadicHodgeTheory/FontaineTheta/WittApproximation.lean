import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FontaineTheta.KernelGenerator
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
namespace LtL_P2_E
open PadicSections.G.SectionDatumSenTheory LtL_P2_A LtL_P2_K
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem exists_integral_poly_simple_root (k : FinitePadicSubfield l) (ϖ : k.1) : ∃ P : ℚ_[l][X], (∀ i, ‖P.coeff i‖ ≤ 1) ∧ aeval ϖ P = 0 ∧
    aeval ϖ (derivative P) ≠ 0 := by
  have : FiniteDimensional ℚ_[l] k.1 := k.2
  have hint : IsIntegral ℚ_[l] ϖ := IsIntegral.of_finite ℚ_[l] ϖ
  set E := minpoly ℚ_[l] ϖ with hE
  have hsep : E.Separable := (minpoly.irreducible hint).separable
  set C := ∑ i ∈ Finset.range (E.natDegree + 1), ‖E.coeff i‖ + 1 with hC
  have hCpos : 0 < C := by positivity
  have hCb : ∀ i, ‖E.coeff i‖ ≤ C := by
    intro i
    by_cases hi : i ≤ E.natDegree
    · have := Finset.single_le_sum (f := fun j => ‖E.coeff j‖) (fun j _ => norm_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; exact hCpos.le
  have hl1 : ‖(l : ℚ_[l])‖ < 1 := by
    rw [Padic.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1 / C) hl1
  have hl0 : (l : ℚ_[l]) ^ M ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  refine ⟨Polynomial.C ((l : ℚ_[l]) ^ M) * E, fun i => ?_, ?_, ?_⟩
  · rw [coeff_C_mul, norm_mul, norm_pow]
    calc ‖(l : ℚ_[l])‖ ^ M * ‖E.coeff i‖ ≤ (1 / C) * C :=
          mul_le_mul hM.le (hCb i) (norm_nonneg _) (by positivity)
      _ = 1 := by field_simp
  · rw [map_mul, minpoly.aeval, mul_zero]
  · rw [derivative_C_mul, map_mul, aeval_C]
    exact mul_ne_zero ((_root_.map_ne_zero _).mpr hl0) (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ_[l] ϖ))

theorem coe_alg (k : FinitePadicSubfield l) (d : ℚ_[l]) : ((algebraMap ℚ_[l] k.1 d : k.1) : ℂ_[l]) = algebraMap ℚ_[l] ℂ_[l] d := rfl

theorem val_comp (k : FinitePadicSubfield l) : (k.1.val.toRingHom.comp (algebraMap ℚ_[l] k.1)) = algebraMap ℚ_[l] ℂ_[l] := by
  ext d; rfl

theorem theta_eval_poly (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (Q : ℚ_[l][X]) (y : R) :
    θ (Q.eval₂ (D.al.comp (algebraMap ℚ_[l] k.1)) y) = Q.eval₂ (algebraMap ℚ_[l] ℂ_[l]) (θ y) := by
  rw [hom_eval₂]
  congr 1
  refine RingHom.ext fun d => ?_
  simp only [RingHom.coe_comp, Function.comp_apply, hB.2.1]
  rfl

theorem eval_padic_polynomial_coe_eq_aeval (Q : ℚ_[l][X]) (c : k.1) :
    Q.eval₂ (algebraMap ℚ_[l] ℂ_[l]) (c : ℂ_[l]) = ((aeval c Q : k.1) : ℂ_[l]) := by
  rw [aeval_def]
  change _ = k.1.val.toRingHom (eval₂ _ c Q)
  rw [hom_eval₂, val_comp]
  rfl

theorem approx (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (om : WittVector l O →+* R) (hom : IsWittLiftOfTeichmuller D te om)
    (P : ℚ_[l][X]) (hP : ∀ i, ‖P.coeff i‖ ≤ 1) (y : O) (N : ℕ) :
    ∃ x : WittVector l O, ∃ a ∈ D.A,
      P.eval₂ (D.al.comp (algebraMap ℚ_[l] k.1)) (te y : R) = om x + (l : R) ^ N * a := by
  have hdec : ∀ i, ∃ n : ℕ, ∃ d : ℚ_[l], ‖d‖ ≤ 1 ∧ P.coeff i = n + (l : ℚ_[l]) ^ N * d := by
    intro i
    let c : ℤ_[l] := ⟨P.coeff i, hP i⟩
    refine ⟨PadicInt.appr c N, ?_⟩
    have h := PadicInt.appr_spec N c
    rw [Ideal.mem_span_singleton] at h
    obtain ⟨d, hd⟩ := h
    refine ⟨(d : ℚ_[l]), d.2, ?_⟩
    have e := congrArg (fun z : ℤ_[l] => (z : ℚ_[l])) hd
    simp only [PadicInt.coe_sub, PadicInt.coe_natCast, PadicInt.coe_mul, PadicInt.coe_pow] at e
    have ec : ((c : ℤ_[l]) : ℚ_[l]) = P.coeff i := rfl
    rw [ec] at e
    rw [← e]; ring
  choose n d hd hnd using hdec
  have hal : ∀ i, D.al (algebraMap ℚ_[l] k.1 (P.coeff i)) = (n i : R) + (l : R) ^ N * D.al (algebraMap ℚ_[l] k.1 (d i)) := by
    intro i; rw [hnd i]; simp
  have hA : ∀ i, D.al (algebraMap ℚ_[l] k.1 (d i)) ∈ D.A := by
    intro i
    refine (D.cst _ ?_).1
    rw [coe_alg]
    have h : ‖algebraMap ℚ_[l] ℂ_[l] (d i)‖ = ‖d i‖ := PadicComplex.norm_extends' l (d i)
    rw [h]; exact hd i
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), (n i : WittVector l O) * (WittVector.teichmuller l y) ^ i,
    ∑ i ∈ Finset.range (P.natDegree + 1), D.al (algebraMap ℚ_[l] k.1 (d i)) * (te y : R) ^ i, ?_, ?_⟩
  · exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hA i) (Subring.pow_mem _ (te y).2 _)
  · rw [eval₂_eq_sum_range, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, hal, map_mul, map_natCast, map_pow, hom.2.1 y]
    ring
end LtL_P2_E
end PadicSections.G.LocalCurveModels
