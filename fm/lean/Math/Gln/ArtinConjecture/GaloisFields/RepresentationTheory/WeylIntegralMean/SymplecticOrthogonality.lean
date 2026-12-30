import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylIntegralMean.UnitaryOrthogonality
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MatchedMeanOne
open ArtinGalois.AutomorphicAnalyticInputs

theorem alternantC_eq_sum_perm {n : ℕ} (l : Fin n → ℤ) (t : Fin n → ℂ) :
    weylNumeratorSp l t = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ j, (t j ^ (l (σ j) + n - (σ j).val) - t j ^ (-(l (σ j) + n - (σ j).val))) := by
  unfold weylNumeratorSp
  rw [det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

def gC (a b : ℤ) (z : ℂ) : ℂ := (z ^ a - z ^ (-a)) * (z ^ (-b) - z ^ b)

theorem cont_circ (k : ℤ) : Continuous fun θ : ℝ => exp (2 * Real.pi * I * θ) ^ k :=
  Continuous.zpow₀ (by fun_prop) _ fun θ => Or.inl (exp_ne_zero _)

theorem integral_gC_eq_ite (a b : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∫ θ in Set.Ioc (0 : ℝ) 1, gC a b (exp (2 * Real.pi * I * θ)) = if a = b then 2 else 0 := by
  have e : ∀ θ : ℝ, gC a b (exp (2 * Real.pi * I * θ)) =
      exp (2 * Real.pi * I * θ) ^ (a - b) - exp (2 * Real.pi * I * θ) ^ (a + b) -
        exp (2 * Real.pi * I * θ) ^ (-a - b) + exp (2 * Real.pi * I * θ) ^ (b - a) := by
    intro θ
    have h0 := exp_ne_zero (2 * Real.pi * I * θ)
    unfold gC
    simp only [sub_eq_add_neg, zpow_add₀ h0]
    ring
  simp only [e]
  have hi : ∀ k : ℤ, IntegrableOn (fun θ : ℝ => exp (2 * Real.pi * I * θ) ^ k) (Set.Ioc 0 1) :=
    fun k => (cont_circ k).integrableOn_Ioc
  have i12 : IntegrableOn (fun θ : ℝ => exp (2 * Real.pi * I * θ) ^ (a - b) - exp (2 * Real.pi * I * θ) ^ (a + b))
      (Set.Ioc 0 1) := (hi _).sub (hi _)
  have hintegrableThreeTerms : IntegrableOn (fun θ : ℝ => exp (2 * Real.pi * I * θ) ^ (a - b) - exp (2 * Real.pi * I * θ) ^ (a + b) -
      exp (2 * Real.pi * I * θ) ^ (-a - b)) (Set.Ioc 0 1) := i12.sub (hi _)
  have s1 := integral_add hintegrableThreeTerms (hi (b - a))
  have s2 := integral_sub i12 (hi (-a - b))
  have s3 := integral_sub (hi (a - b)) (hi (a + b))
  beta_reduce at s1 s2 s3
  rw [s1, s2, s3]
  simp only [circ_int]
  by_cases hab : a = b
  · subst hab
    have h1 : a + a ≠ 0 := by omega
    have h2 : -a - a ≠ 0 := by omega
    simp [h1, h2]
    norm_num
  · have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
    have h2 : a + b ≠ 0 := by omega
    have h3 : -a - b ≠ 0 := by omega
    have h4 : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    simp [h1, h2, h3, h4, hab]

theorem alternantC_mul_conj_eq_sum {n : ℕ} (l : Fin n → ℤ) (θ : Fin n → ℝ) :
    weylNumeratorSp l (ep θ) * conj (weylNumeratorSp (0 : Fin n → ℤ) (ep θ)) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ j, gC (l (σ j) + n - (σ j).val) ((0 : ℤ) + n - (τ j).val) (ep θ j) := by
  rw [alternantC_eq_sum_perm, alternantC_eq_sum_perm, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [map_mul, map_intCast, map_prod]
  simp only [Pi.zero_apply, map_sub, conj_zpow_of_norm (norm_torusExp θ _), neg_neg]
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  rfl

theorem integral_altC_orthogonal {n : ℕ} (l : Fin n → ℤ) (hl : StrictAnti fun i : Fin n => l i + n - i.val)
    (hl1 : ∀ i : Fin n, 1 ≤ l i + n - i.val) :
    ∫ θ, weylNumeratorSp l (ep θ) * conj (weylNumeratorSp (0 : Fin n → ℤ) (ep θ)) ∂nu n =
      if ∀ i, l i = 0 then (((2 ^ n * n.factorial : ℕ)) : ℂ) else 0 := by
  set e : Fin n → ℤ := fun i => l i + n - i.val with he
  set d : Fin n → ℤ := fun i => (0 : ℤ) + n - i.val with hd
  have hdA : StrictAnti d := by
    intro a b hab; simp only [hd]; have : (a.val : ℤ) < b.val := by exact_mod_cast hab
    linarith
  have hd1 : ∀ i : Fin n, 1 ≤ d i := by
    intro i; simp only [hd]; have := i.isLt; omega
  simp only [alternantC_mul_conj_eq_sum]
  show ∫ θ, ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ j, gC (e (σ j)) (d (τ j)) (ep θ j) ∂nu n = _
  have hint : ∀ σ τ : Equiv.Perm (Fin n), Integrable (fun θ => ∏ j, gC (e (σ j)) (d (τ j)) (ep θ j)) (nu n) := by
    intro σ τ
    refine integrable_nu _ ?_ (4 ^ n) fun θ => ?_
    · refine continuous_finsetProd _ fun j _ => ?_
      have hc : ∀ k : ℤ, Continuous fun θ : Fin n → ℝ => ep θ j ^ k := fun k =>
        Continuous.zpow₀ ((continuous_apply j).comp continuous_torusExp) _ fun θ => Or.inl (torusExp_ne_zero θ j)
      unfold gC
      exact ((hc _).sub (hc _)).mul ((hc _).sub (hc _))
    · rw [norm_prod]
      calc ∏ j, ‖gC (e (σ j)) (d (τ j)) (ep θ j)‖ ≤ ∏ _j : Fin n, (4 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => by
              unfold gC
              rw [norm_mul]
              have h1 : ∀ k : ℤ, ‖ep θ j ^ k‖ = 1 := fun k => by rw [norm_zpow, norm_torusExp, _root_.one_zpow]
              calc _ ≤ (‖ep θ j ^ e (σ j)‖ + ‖ep θ j ^ (-e (σ j))‖) * (‖ep θ j ^ (-d (τ j))‖ + ‖ep θ j ^ d (τ j)‖) :=
                    mul_le_mul (norm_sub_le _ _) (norm_sub_le _ _) (norm_nonneg _) (by positivity)
                _ = 4 := by rw [h1, h1, h1, h1]; norm_num
        _ = 4 ^ n := by simp
  rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => (hint σ τ).const_mul _]
  rw [Finset.sum_congr rfl fun σ _ => integral_finsetSum _ fun τ _ => (hint σ τ).const_mul _]
  simp only [integral_const_mul]
  have hval : ∀ σ τ : Equiv.Perm (Fin n), ∫ θ, ∏ j, gC (e (σ j)) (d (τ j)) (ep θ j) ∂nu n =
      if σ = τ ∧ ∀ i, l i = 0 then (2 : ℂ) ^ n else 0 := by
    intro σ τ
    rw [int_prod (fun j z => gC (e (σ j)) (d (τ j)) z)]
    simp only [fun j => integral_gC_eq_ite (e (σ j)) (d (τ j)) (hl1 (σ j)) (hd1 (τ j))]
    rw [Finset.prod_ite_zero]
    have key : (∀ j ∈ Finset.univ, e (σ j) = d (τ j)) ↔ (σ = τ ∧ ∀ i, l i = 0) := by
      constructor
      · intro h
        obtain ⟨hst, hc⟩ := perm_shift e d hl hdA σ τ 0 fun j => by rw [add_zero]; exact h j (Finset.mem_univ _)
        refine ⟨hst, fun i => ?_⟩
        have := hc i; simp only [he, hd] at this; linarith
      · rintro ⟨rfl, hc⟩ j _
        simp only [he, hd, hc]
    simp only [key, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [hval, mul_ite, mul_zero]
  by_cases hP : ∀ i, l i = 0
  · simp only [hP, and_true, implies_true, if_true]
    rw [Finset.sum_congr rfl fun σ _ => Finset.sum_ite_eq Finset.univ σ _]
    simp [sign_sq, Fintype.card_perm, mul_comm]
  · simp [hP]

end ArtinGaloisProofs.MatchedMeanOne
