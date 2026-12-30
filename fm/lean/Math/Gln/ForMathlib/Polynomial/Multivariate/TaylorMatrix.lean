import Gln.ForMathlib.Polynomial.Multivariate.Taylor
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Finset Matrix

variable {A ι : Type*} [CommRing A] [Fintype ι] {d : ℕ}

def taylorMatrix (g : ι → A) : Matrix (ι → Fin d) (ι → Fin d) A :=
  fun e e' : ι → Fin d => ∏ i, (e' i : ℕ).choose (e i) * g i ^ (e' i - e i : ℕ)

variable (g : ι → A) {e e' : ι → Fin d}

@[simp] theorem taylorMatrix_self : taylorMatrix g e e = 1 := by simp [taylorMatrix]

theorem le_of_taylorMatrix_ne_zero (ne : taylorMatrix g e e' ≠ 0) : e ≤ e' := fun i =>
  not_lt.1 fun lt => ne (prod_eq_zero (mem_univ i) (by simp [Nat.choose_eq_zero_of_lt lt]))

theorem det_submatrix_taylorMatrix {σ : Type*} [Fintype σ] [DecidableEq σ] (i : σ ↪ ι → Fin d) :
    ((taylorMatrix g).submatrix i i).det = 1 := by
  let _ : LinearOrder ι := .lift' _ (Fintype.equivFin ι).injective
  let _ : LinearOrder σ := .lift' (toLex ∘ i) i.injective
  have triangular : IsUpperTriangular ((taylorMatrix g).submatrix i i) := fun e e' lt =>
    of_not_not fun ne => lt.not_ge (Pi.toLex_monotone (le_of_taylorMatrix_ne_zero g ne))
  convert! (det_of_isUpperTriangular triangular).trans (prod_eq_one fun _ _ => taylorMatrix_self g)

namespace MvPolynomial

variable {σ : Type*} (v : ι ↪ σ)

noncomputable def boxExponent : (ι → Fin d) ↪ σ →₀ ℕ where
  toFun e := (Finsupp.equivFunOnFinite.symm (Fin.val ∘ e)).embDomain v
  inj' _ _ eq := _root_.funext fun i => Fin.ext (by simpa using congr($eq (v i)))

@[to_additive]
theorem prod_boxExponent {M : Type*} [CommMonoid M] {f : σ → ℕ → M} (one : ∀ x, f x 0 = 1) :
    (boxExponent v e).prod f = ∏ i, f (v i) (e i) :=
  Finsupp.prod_embDomain.trans (Finsupp.prod_fintype _ _ fun _ => one _)

theorem prod_X_add_C_pow_eq_sum [DecidableEq ι] (e' : ι → Fin d) :
    ∏ i, (X (v i) + C (g i)) ^ (e' i : ℕ) =
      ∑ e, taylorMatrix g e e' • monomial (boxExponent v e) (1 : A) := by
  have factor (i) (n : Fin d) : (X (v i) + C (g i)) ^ n.1 =
      ∑ k : Fin d, (n.1.choose k * g i ^ (n - k : ℕ)) • X (v i) ^ k.1 := by
    rw [add_pow, sum_subset (range_mono n.2) (by simp +contextual [Nat.choose_eq_zero_of_lt]),
      sum_range]
    simp [smul_eq_C_mul, mul_comm, mul_assoc]
  simp [factor, prod_univ_sum, taylorMatrix, monomial_eq, prod_boxExponent, smul_eq_C_mul,
    prod_mul_distrib]

theorem coeff_taylor_boxExponent [DecidableEq ι] (a : σ → A) {P : MvPolynomial σ A}
    (hP : ∀ m ∈ P.support, ↑m.support ⊆ Set.range v ∧ m.degree < d) (e : ι → Fin d) :
    (taylor a P).coeff (boxExponent v e) =
      (taylorMatrix (a ∘ v) *ᵥ fun e' => P.coeff (boxExponent v e')) e := by
  classical
  set m : (ι → Fin d) ↪ σ →₀ ℕ := boxExponent v
  have subset : P.support ⊆ univ.map m := fun μ mem => by
    obtain ⟨subset, lt⟩ := hP μ mem
    refine mem_map.2 ⟨fun i => ⟨μ (v i), (μ.le_degree _).trans_lt lt⟩, mem_univ _, ?_⟩
    exact (congrArg (Finsupp.embDomain v)
      (by ext; rfl)).trans (Finsupp.embDomain_comapDomain subset)
  have expansion : P = ∑ e', P.coeff (m e') • monomial (m e') 1 := by
    rw [← sum_map univ m fun μ => P.coeff μ • monomial μ 1,
      ← sum_subset subset (by simp +contextual)]
    simp [smul_monomial]
  have binomial (e') :
      taylor a (monomial (m e') 1) = ∑ e, taylorMatrix (a ∘ v) e e' • monomial (m e) 1 := by
    rw [← prod_X_add_C_pow_eq_sum, taylor_monomial, prod_boxExponent v fun _ => pow_zero _]
    simp
  conv_lhs => rw [expansion]
  simp [binomial, mulVec, dotProduct, mul_comm]

end MvPolynomial
