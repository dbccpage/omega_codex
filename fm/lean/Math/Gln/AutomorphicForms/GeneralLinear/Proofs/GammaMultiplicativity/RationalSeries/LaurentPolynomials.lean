import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RationalSeries.Coefficients

open Filter Complex Polynomial
open scoped Classical Topology
open GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.RationalSeriesExtension

variable {n : ℕ}

theorem lp_const (c : ℂ) : LPf fun _ : Fin n → ℂ => c := ⟨MvPolynomial.C c, 0, fun β _ => by simp⟩

theorem lp_mul {f g : (Fin n → ℂ) → ℂ} (hf : LPf f) (hg : LPf g) : LPf fun β => f β * g β := by
  obtain ⟨p, N, hp⟩ := hf
  obtain ⟨p', N', hp'⟩ := hg
  exact ⟨p * p', N + N', fun β hβ => by rw [map_mul, ← hp β hβ, ← hp' β hβ, pow_add]; ring⟩

theorem lp_add {f g : (Fin n → ℂ) → ℂ} (hf : LPf f) (hg : LPf g) : LPf fun β => f β + g β := by
  obtain ⟨p, N, hp⟩ := hf
  obtain ⟨p', N', hp'⟩ := hg
  refine ⟨p * (∏ i, MvPolynomial.X i) ^ N' + p' * (∏ i, MvPolynomial.X i) ^ N, N + N', fun β hβ => ?_⟩
  simp only [map_add, map_mul, map_pow, map_prod, MvPolynomial.eval_X]
  rw [← hp β hβ, ← hp' β hβ, pow_add]; ring

theorem lp_sum {ι : Type} (s : Finset ι) (f : ι → (Fin n → ℂ) → ℂ) (h : ∀ i ∈ s, LPf (f i)) : LPf fun β => ∑ i ∈ s, f i β := by
  induction s using Finset.induction_on with
  | empty => simpa using lp_const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact lp_add (h a (Finset.mem_insert_self ..)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem lp_sub {f g : (Fin n → ℂ) → ℂ} (hf : LPf f) (hg : LPf g) : LPf fun β => f β - g β := by
  have := lp_add hf (lp_mul (lp_const (-1)) hg)
  simpa [sub_eq_add_neg] using this

theorem lp_dom {D : Set (Fin n → ℂ)} (hD : D ⊆ Tor n) (hZ : IsZariskiDenseSet D) {f g : (Fin n → ℂ) → ℂ} (hf : LPf f) (hg : LPf g)
    (h : ∀ β ∈ D, f β * g β = 0) : (∀ β ∈ Tor n, f β = 0) ∨ ∀ β ∈ Tor n, g β = 0 := by
  obtain ⟨p, N, hp⟩ := hf
  obtain ⟨p', N', hp'⟩ := hg
  have h0 : p * p' = 0 := hZ _ fun β hβ => by
    rw [map_mul, ← hp β (hD hβ), ← hp' β (hD hβ)]
    calc _ = (f β * g β) * ((∏ i, β i) ^ N * (∏ i, β i) ^ N') := by ring
      _ = 0 := by rw [h β hβ, zero_mul]
  have hne : ∀ β ∈ Tor n, ∀ N : ℕ, (∏ i, β i) ^ N ≠ 0 := fun β hβ N => pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => hβ i)
  rcases mul_eq_zero.1 h0 with h1 | h1
  · left; intro β hβ
    have := hp β hβ
    rw [h1, map_zero] at this
    exact (mul_eq_zero.1 this).resolve_right (hne β hβ N)
  · right; intro β hβ
    have := hp' β hβ
    rw [h1, map_zero] at this
    exact (mul_eq_zero.1 this).resolve_right (hne β hβ N')

noncomputable def F (P : ℂ[X]) (b : ℂ) : ℂ[X] := ∑ e ∈ Finset.range (P.natDegree + 1), C (P.coeff e * b ^ e) * X ^ (P.natDegree - e)

theorem F_eval (P : ℂ[X]) (b x : ℂ) (hx : x ≠ 0) : P.eval (b / x) * x ^ P.natDegree = (F P b).eval x := by
  rw [eval_eq_sum_range, Finset.sum_mul, F, eval_finsetSum]
  refine Finset.sum_congr rfl fun e he => ?_
  have he' : e ≤ P.natDegree := by have := Finset.mem_range.1 he; omega
  have : x ^ P.natDegree = x ^ e * x ^ (P.natDegree - e) := by rw [← pow_add, Nat.add_sub_cancel' he']
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [this, div_pow]; field_simp

theorem F_zero (P : ℂ[X]) (b : ℂ) : (F P b).coeff 0 = P.leadingCoeff * b ^ P.natDegree := by
  simp only [F, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single P.natDegree]
  · simp
  · intro e he hne
    have := Finset.mem_range.1 he
    rw [if_neg (by omega)]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h

theorem F_lp (P : ℂ[X]) (j : Fin n) (lam : ℂ) (ν : ℕ) : LPf fun β : Fin n → ℂ => (F P (β j * lam)).coeff ν := by
  simp only [F, finsetSum_coeff, coeff_C_mul_X_pow]
  refine lp_sum _ _ fun e _ => ?_
  by_cases h : ν = P.natDegree - e
  · simp only [if_pos h]
    exact ⟨MvPolynomial.C (P.coeff e) * (MvPolynomial.X j * MvPolynomial.C lam) ^ e, 0, fun β _ => by simp⟩
  · simp only [if_neg h]; exact lp_const 0

theorem prod_lp {ι : Type} (s : Finset ι) (G : ι → (Fin n → ℂ) → ℂ[X]) (h : ∀ i ∈ s, ∀ ν, LPf fun β => (G i β).coeff ν) :
    ∀ ν, LPf fun β => (∏ i ∈ s, G i β).coeff ν := by
  induction s using Finset.induction_on with
  | empty => intro ν; simp only [Finset.prod_empty, coeff_one]; exact lp_const _
  | insert a s ha ih =>
    intro ν
    simp only [Finset.prod_insert ha, coeff_mul]
    exact lp_sum _ _ fun x _ => lp_mul (h a (Finset.mem_insert_self ..) _) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) _)

noncomputable def ScaledPolynomialProduct₂ (P : Fin n → ℂ[X]) (lam : ℂ) (β : Fin n → ℂ) : ℂ[X] := ∏ j, F (P j) (β j * lam)
noncomputable def dP (P : Fin n → ℂ[X]) : ℕ := ∑ j, (P j).natDegree

theorem prod_eval_mul_pow_eq_eval_Ph (P : Fin n → ℂ[X]) (lam : ℂ) (β : Fin n → ℂ) (x : ℂ) (hx : x ≠ 0) :
    (∏ j, (P j).eval (β j * (lam / x))) * x ^ dP P = (ScaledPolynomialProduct₂ P lam β).eval x := by
  rw [ScaledPolynomialProduct₂, eval_prod, dP, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [← F_eval _ _ _ hx, mul_div_assoc]

theorem scaledPolynomialProduct_coeff_zero_ne_zero (P : Fin n → ℂ[X]) (lam : ℂ) (β : Fin n → ℂ) (hl : lam ≠ 0) (hP : ∀ j, P j ≠ 0) (hβ : β ∈ Tor n) : (ScaledPolynomialProduct₂ P lam β).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero, ScaledPolynomialProduct₂, eval_prod, Finset.prod_ne_zero_iff]
  intro j _
  rw [← coeff_zero_eq_eval_zero, F_zero]
  exact mul_ne_zero (leadingCoeff_ne_zero.2 (hP j)) (pow_ne_zero _ (mul_ne_zero (hβ j) hl))

theorem scaledPolynomialProduct_coeff_laurent (P : Fin n → ℂ[X]) (lam : ℂ) (ν : ℕ) : LPf fun β => (ScaledPolynomialProduct₂ P lam β).coeff ν :=
  prod_lp _ _ (fun j _ ν => F_lp (P j) j lam ν) ν

theorem t_lp (P : Fin n → ℂ[X]) (lam : ℂ) (A : ℕ → (Fin n → ℂ) → ℂ) (hA : ∀ ν, LPf (A ν)) (ν : ℕ) :
    LPf fun β => PowerSeries.coeff ν ((ScaledPolynomialProduct₂ P lam β : PowerSeries ℂ) * PowerSeries.mk fun μ => A μ β) := by
  simp only [PowerSeries.coeff_mul, Polynomial.coeff_coe, PowerSeries.coeff_mk]
  exact lp_sum _ _ fun x _ => lp_mul (scaledPolynomialProduct_coeff_laurent P lam _) (hA _)

end GeneralLinearForms.Proofs₂.RationalSeriesExtension
