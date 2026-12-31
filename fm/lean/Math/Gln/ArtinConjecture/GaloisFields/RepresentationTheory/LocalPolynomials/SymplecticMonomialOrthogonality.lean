import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.UnitaryMonomialOrthogonality
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGaloisProofs.MatchedMeanOne ArtinGalois.AutomorphicAnalyticInputs

def symplecticTorusMonomial {n : ℕ} (b : Fin n → ℤ) (θ : Fin n → ℝ) : ℂ := ∏ j, ep θ j ^ b j

def wSp (n : ℕ) (θ : Fin n → ℝ) : ℂ := (((‖weylNumeratorSp (0 : Fin n → ℤ) (ep θ)‖ ^ 2 : ℝ)) : ℂ)

theorem integral_zpow_mul_gC_eq_zero (b a c : ℤ) (hc : 0 ≤ c) (h : |b| < a - c) :
    ∫ θ in Set.Ioc (0 : ℝ) 1, exp (2 * Real.pi * I * θ) ^ b * gC a c (exp (2 * Real.pi * I * θ)) = 0 := by
  have e : ∀ θ : ℝ, exp (2 * Real.pi * I * θ) ^ b * gC a c (exp (2 * Real.pi * I * θ)) =
      exp (2 * Real.pi * I * θ) ^ (b + a - c) - exp (2 * Real.pi * I * θ) ^ (b + a + c) -
        exp (2 * Real.pi * I * θ) ^ (b - a - c) + exp (2 * Real.pi * I * θ) ^ (b - a + c) := by
    intro θ
    have h0 := exp_ne_zero (2 * Real.pi * I * θ)
    unfold gC
    simp only [sub_eq_add_neg, zpow_add₀ h0, _root_.zpow_neg]
    ring
  simp only [e]
  have hi : ∀ k : ℤ, IntegrableOn (fun θ : ℝ => exp (2 * Real.pi * I * θ) ^ k) (Set.Ioc 0 1) :=
    fun k => (cont_circ k).integrableOn_Ioc
  have i12 : IntegrableOn (fun θ : ℝ => exp (2 * Real.pi * I * θ) ^ (b + a - c) -
      exp (2 * Real.pi * I * θ) ^ (b + a + c)) (Set.Ioc 0 1) := (hi _).sub (hi _)
  have hintegrableThreeTerms : IntegrableOn (fun θ : ℝ => exp (2 * Real.pi * I * θ) ^ (b + a - c) -
      exp (2 * Real.pi * I * θ) ^ (b + a + c) - exp (2 * Real.pi * I * θ) ^ (b - a - c)) (Set.Ioc 0 1) :=
    i12.sub (hi _)
  have s1 := integral_add hintegrableThreeTerms (hi (b - a + c))
  have s2 := integral_sub i12 (hi (b - a - c))
  have s3 := integral_sub (hi (b + a - c)) (hi (b + a + c))
  beta_reduce at s1 s2 s3
  rw [s1, s2, s3]
  simp only [circ_int]
  have hb := abs_lt.1 (lt_of_le_of_lt (le_refl |b|) h)
  have h1 : b + a - c ≠ 0 := by have := le_abs_self b; have := neg_abs_le b; omega
  have h2 : b + a + c ≠ 0 := by have := le_abs_self b; have := neg_abs_le b; omega
  have h3 : b - a - c ≠ 0 := by have := le_abs_self b; have := neg_abs_le b; omega
  have h4 : b - a + c ≠ 0 := by have := le_abs_self b; have := neg_abs_le b; omega
  simp [h1, h2, h3, h4]

theorem integral_monomial_mul_symplecticCharacter_eq_zero {n : ℕ} (b : Fin n → ℤ) (μ : UnitaryLift.Dom n) (h : ∑ j, |b j| < ∑ i, μ.1 i) :
    ∫ θ, symplecticTorusMonomial b θ * (UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)) * wSp n θ) ∂nu n = 0 := by
  set e : Fin n → ℤ := fun i => μ.1 i + n - i.val with he
  set d : Fin n → ℤ := fun i => (0 : ℤ) + n - i.val with hd
  have ee : ∀ θ : Fin n → ℝ, symplecticTorusMonomial b θ * (UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ)) * wSp n θ) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ j, (ep θ j ^ b j * gC (e (σ j)) (d (τ j)) (ep θ j)) := by
    intro θ
    have hz : symplecticTorusUnits θ = fun i => Units.mk0 (ep θ i) (torusExp_ne_zero θ i) := rfl
    rw [wSp, ofReal_norm_sq_eq_mul_conj, ← mul_assoc (UnitaryLift.symplecticCharacter _ _), hz, ← symplecticAlternant_eq,
      UnitaryLift.symplecticWeylCharacterFormula_holds₂ n μ.1 _ μ.2.1 μ.2.2, symplecticAlternant_eq, symplecticAlternant_eq, alternantC_mul_conj_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [symplecticTorusMonomial, mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [ee]
  have hint : ∀ σ τ : Equiv.Perm (Fin n), Integrable (fun θ => ∏ j, (ep θ j ^ b j * gC (e (σ j)) (d (τ j)) (ep θ j)))
      (nu n) := by
    intro σ τ
    have hc : ∀ (j : Fin n) (k : ℤ), Continuous fun θ : Fin n → ℝ => ep θ j ^ k := fun j k =>
      Continuous.zpow₀ ((continuous_apply j).comp continuous_torusExp) _ fun θ => Or.inl (torusExp_ne_zero θ j)
    refine integrable_nu _ ?_ (4 ^ n) fun θ => ?_
    · refine continuous_finsetProd _ fun j _ => ?_
      unfold gC
      exact (hc j _).mul (((hc j _).sub (hc j _)).mul ((hc j _).sub (hc j _)))
    · rw [norm_prod]
      have h1 : ∀ (j : Fin n) (k : ℤ), ‖ep θ j ^ k‖ = 1 := fun j k => by rw [norm_zpow, norm_torusExp, _root_.one_zpow]
      calc ∏ j, ‖ep θ j ^ b j * gC (e (σ j)) (d (τ j)) (ep θ j)‖ ≤ ∏ _j : Fin n, (4 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => by
              unfold gC
              rw [norm_mul, norm_mul, h1]
              calc _ ≤ 1 * ((‖ep θ j ^ e (σ j)‖ + ‖ep θ j ^ (-e (σ j))‖) *
                    (‖ep θ j ^ (-d (τ j))‖ + ‖ep θ j ^ d (τ j)‖)) :=
                    mul_le_mul le_rfl (mul_le_mul (norm_sub_le _ _) (norm_sub_le _ _) (norm_nonneg _)
                      (by positivity)) (by positivity) zero_le_one
                _ = 4 := by rw [h1, h1, h1, h1]; norm_num
        _ = 4 ^ n := by simp
  rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => (hint σ τ).const_mul _]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [integral_finsetSum _ fun τ _ => (hint σ τ).const_mul _]
  refine Finset.sum_eq_zero fun τ _ => ?_
  rw [integral_const_mul, int_prod (fun j z => z ^ b j * gC (e (σ j)) (d (τ j)) z)]
  suffices hex : ∃ j, |b j| < e (σ j) - d (τ j) by
    obtain ⟨j, hj⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (integral_zpow_mul_gC_eq_zero _ _ _ (by simp only [hd]; have := (τ j).isLt; omega) hj),
      mul_zero]
  by_contra hno
  push_neg at hno
  have s1 : ∑ j, (e (σ j) - d (τ j)) ≤ ∑ j, |b j| := Finset.sum_le_sum fun j _ => hno j
  rw [Finset.sum_sub_distrib, Equiv.sum_comp σ e, Equiv.sum_comp τ d] at s1
  have s2 : ∑ i, e i - ∑ i, d i = ∑ i, μ.1 i := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; simp only [he, hd]; ring
  linarith

end ArtinGaloisProofs.a12_l7n_triv7
