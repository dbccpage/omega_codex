import Gln.ForMathlib.Polynomial.Divisibility.Relations
import Gln.ForMathlib.Field.Transcendence.Derivation
import Gln.ForMathlib.Compatibility02.Lemmas
later_mathlib

open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {R : Type*} [CommRing R]

noncomputable def derivX : Derivation R R[X][Y] R[X][Y] :=
  (PolynomialModule.equivPolynomialSelf (R := R[X])).toLinearMap.compDer
    (derivative' (R := R)).mapCoeffs

@[simp] theorem coeff_derivX (G : R[X][Y]) (n : ℕ) :
    (derivX G).coeff n = derivative (G.coeff n) :=
  rfl

@[simp] theorem derivX_C (p : R[X]) : derivX (C p : R[X][Y]) = C (derivative p) := by
  ext n : 2
  simp [coeff_C, apply_ite derivative]

@[simp] theorem derivX_Y : derivX (Y : R[X][Y]) = 0 := by
  ext n : 2
  simp [coeff_X, apply_ite derivative]

theorem derivative_derivX (G : R[X][Y]) :
    derivative (derivX G) = derivX (derivative G) := by
  ext n : 2
  simp [coeff_derivative]

theorem derivX_map {S : Type*} [CommRing S] (φ : R →+* S) (G : R[X][Y]) :
    derivX (G.map (mapRingHom φ)) = (derivX G).map (mapRingHom φ) :=
  Polynomial.ext (by simp)

theorem equivMvPolynomial_monomial (i j : ℕ) (r : R) :
    equivMvPolynomial R (monomial i (monomial j r)) =
      MvPolynomial.monomial (.single 0 j + .single 1 i) r := by
  rw [MvPolynomial.monomial_add_single, ← MvPolynomial.C_mul_X_pow_eq_monomial]
  simp [← C_mul_X_pow_eq_monomial]

theorem coeff_equivMvPolynomial (G : R[X][Y]) (a : Fin 2 →₀ ℕ) :
    (equivMvPolynomial R G).coeff a = (G.coeff (a 1)).coeff (a 0) := by
  induction G using Polynomial.induction_on' with
  | add G H hG hH => simp [hG, hH]
  | monomial i p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, MvPolynomial.coeff_add, Polynomial.coeff_add, hp, hq]
    | monomial j r =>
      calc (equivMvPolynomial R (monomial i (monomial j r))).coeff a
          = if i = a 1 ∧ j = a 0 then r else 0 := by
            simp only [equivMvPolynomial_monomial, MvPolynomial.coeff_monomial]
            simp [Finsupp.ext_iff, Fin.forall_fin_two, and_comm]
        _ = ((monomial i (monomial j r)).coeff (a 1)).coeff (a 0) := by
            by_cases hi : i = a 1 <;> simp [coeff_monomial, Finsupp.single_apply, hi]

theorem natDegree_coeff_le_totalDegree (G : R[X][Y]) (i : ℕ) :
    (G.coeff i).natDegree ≤ (equivMvPolynomial R G).totalDegree := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun j lt ↦ ?_
  simpa [coeff_equivMvPolynomial] using MvPolynomial.coeff_eq_zero_of_totalDegree_lt
    (f := equivMvPolynomial R G) (d := .single 0 j + .single 1 i)
    (lt.trans_le ((Finsupp.le_degree 0 _).trans' (by simp)))

theorem sum_support_equivMvPolynomial {M : Type*} [AddCommMonoid M] (G : R[X][Y]) (f : R → M) :
    ∑ a ∈ (equivMvPolynomial R G).support, f ((equivMvPolynomial R G).coeff a) =
      ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, f ((G.coeff i).coeff j) := by
  let e : (Fin 2 →₀ ℕ) ≃ Σ _ : ℕ, ℕ :=
    (finTwoArrowEquiv' ℕ).trans ((Equiv.prodComm ℕ ℕ).trans (Equiv.sigmaEquivProd ℕ ℕ).symm)
  have mem_iff (a : Fin 2 →₀ ℕ) : a ∈ (equivMvPolynomial R G).support ↔
      ⟨a 1, a 0⟩ ∈ G.support.sigma fun i ↦ (G.coeff i).support := by
    by_cases zero : G.coeff (a 1) = 0 <;> simp [coeff_equivMvPolynomial, zero]
  rw [Finset.sum_sigma']
  exact Finset.sum_equiv e mem_iff fun a _ ↦ congrArg f (coeff_equivMvPolynomial G a)

theorem equivMvPolynomial_map {S : Type*} [CommRing S] (φ : R →+* S) (G : R[X][Y]) :
    equivMvPolynomial S (G.map (mapRingHom φ)) = MvPolynomial.map φ (equivMvPolynomial R G) := by
  ext a
  simp [coeff_equivMvPolynomial, MvPolynomial.coeff_map]

theorem equivMvPolynomial_derivX (G : R[X][Y]) :
    equivMvPolynomial R (derivX G) = MvPolynomial.pderiv 0 (equivMvPolynomial R G) :=
  (pderiv_zero_equivMvPolynomial G).symm

theorem aeval_equivMvPolynomial {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (x y : A)
    (G : R[X][Y]) : MvPolynomial.aeval ![x, y] (equivMvPolynomial R G) = aevalAeval x y G := by
  have comp_eq : (MvPolynomial.aeval ![x, y]).comp (equivMvPolynomial R).toAlgHom =
      aevalAeval x y := by
    ext <;> simp
  exact congr($comp_eq G)

theorem degreeOf_one_equivMvPolynomial {R : Type*} [CommRing R] (G : R[X][Y]) :
    (equivMvPolynomial R G).degreeOf 1 = G.natDegree := by
  refine eq_of_forall_ge_iff fun n ↦ ?_
  simp only [MvPolynomial.degreeOf_le_iff, MvPolynomial.mem_support_iff, coeff_equivMvPolynomial,
    natDegree_le_iff_coeff_eq_zero, Polynomial.ext_iff, coeff_zero]
  refine ⟨fun le i lt j ↦ ?_, fun zero a ne ↦ not_lt.1 fun lt ↦ ne (zero _ lt _)⟩
  simpa [lt.not_ge] using le (.single 0 j + .single 1 i)

theorem eval_equivMvPolynomial {R : Type*} [CommRing R] (x y : R) (G : R[X][Y]) :
    MvPolynomial.eval ![x, y] (equivMvPolynomial R G) = G.evalEval x y := by
  rw [← coe_aevalAeval_eq_evalEval, ← aeval_equivMvPolynomial, MvPolynomial.aeval_eq_eval]

theorem map_aevalAeval {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (x y : A) (G : R[X][Y]) :
    f (aevalAeval x y G) = aevalAeval (f x) (f y) G := by
  have comp_eq : f.comp (aevalAeval x y) = aevalAeval (f x) (f y) := by ext <;> simp
  exact AlgHom.congr_fun comp_eq G

theorem aevalAeval_map_algebraMap {S A : Type*} [CommRing S] [CommRing A] [Algebra R S]
    [Algebra R A] [Algebra S A] [IsScalarTower R S A] (x y : A) (G : R[X][Y]) :
    aevalAeval x y (G.map (mapRingHom (algebraMap R S))) = aevalAeval x y G := by
  simp only [← aeval_equivMvPolynomial, equivMvPolynomial_map, MvPolynomial.aeval_map_algebraMap]

section Eval

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

theorem aevalAeval_eq_eval₂ (x y : A) (G : R[X][Y]) :
    aevalAeval x y G = G.eval₂ (aeval x : R[X] →ₐ[R] A).toRingHom y := by
  induction G using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, eval₂_add, hP, hQ]
  | monomial n p => simp [← C_mul_X_pow_eq_monomial]

theorem eval_map_aeval_eq_aevalAeval (x y : A) (G : R[X][Y]) :
    (G.map (aeval x : R[X] →ₐ[R] A).toRingHom).eval y = aevalAeval x y G := by
  rw [eval_map, aevalAeval_eq_eval₂]

theorem aevalAeval_mem {σ : Type*} [SetLike σ A] [SubringClass σ A] {O : σ}
    (hO : ∀ a : R, algebraMap R A a ∈ O) {x y : A} (hx : x ∈ O) (hy : y ∈ O) (G : R[X][Y]) :
    aevalAeval x y G ∈ O := by
  rw [← aeval_equivMvPolynomial]
  exact MvPolynomial.eval₂_mem (fun _ _ ↦ hO _) (by simp [Fin.forall_fin_two, hx, hy])

end Eval

theorem _root_.Derivation.map_aevalAeval {A N : Type*} [CommRing A] [Algebra R A] [AddCommGroup N]
    [Module A N] [Module R N] [IsScalarTower R A N] (δ : Derivation R A N) (x y : A)
    (p : R[X][Y]) : δ (aevalAeval x y p) =
      aevalAeval x y (derivX p) • δ x + aevalAeval x y (derivative p) • δ y := by
  simpa [← equivMvPolynomial_derivX, pderiv_one_equivMvPolynomial, aeval_equivMvPolynomial]
    using δ.map_aeval_eq_sum_pderiv ![x, y] (equivMvPolynomial R p)

end Polynomial.Bivariate

namespace BinaryValues

open Polynomial Polynomial.Bivariate
open MvPolynomial (pderiv)

noncomputable def jacobian {R : Type*} [CommRing R] (g h : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 2) R :=
  pderiv 0 g * pderiv 1 h - pderiv 1 g * pderiv 0 h

variable {k : Type*} [Field k] {u v : MvPolynomial (Fin 2) k}

theorem jacobian_aevalAeval (G H : k[X][Y]) : jacobian (aevalAeval u v G) (aevalAeval u v H) =
    aevalAeval u v (derivX G * derivative H - derivative G * derivX H) * jacobian u v := by
  simp only [jacobian, Derivation.map_aevalAeval, smul_eq_mul, map_sub, map_mul]
  ring

end BinaryValues
