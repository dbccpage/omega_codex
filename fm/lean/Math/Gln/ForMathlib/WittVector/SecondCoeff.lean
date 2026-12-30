import Gln.ForMathlib.Derivation.Basic
import Gln.ForMathlib.WittJet.Teichmuller
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Finset MvPolynomial

noncomputable section

namespace WittVector

variable (p : ℕ) {R : Type*} [CommRing R]

def carry (a b : R) : R := -∑ i ∈ Ioo 0 p, (p.choose i / p : ℕ) * a ^ i * b ^ (p - i)

theorem map_carry {R' Φ : Type*} [CommRing R'] [FunLike Φ R R'] [RingHomClass Φ R R'] (φ : Φ)
    (a b : R) : φ (carry p a b) = carry p (φ a) (φ b) := by
  simp [carry]

variable {p} [Fact p.Prime]

theorem natCast_mul_carry (a b : R) : p * carry p a b = a ^ p + b ^ p - (a + b) ^ p := by
  simp [carry, add_pow_prime_eq' (Fact.out : p.Prime), mul_comm, mul_assoc, mul_left_comm]

theorem derivation_carry {K : Type*} [CommRing K] [Algebra K R] (D : Derivation K R R) (a b : R) :
    D (carry p a b) = a ^ (p - 1) * D a + b ^ (p - 1) * D b - (a + b) ^ (p - 1) * D (a + b) := by
  have pderiv_eq (i : Fin 2) : pderiv i (carry p (X 0) (X 1) : MvPolynomial (Fin 2) ℤ) =
      X i ^ (p - 1) - (X 0 + X 1) ^ (p - 1) := by
    apply mul_left_cancel₀ (NeZero.natCast_ne p _)
    have eq := natCast_mul_carry (p := p) (X 0 : MvPolynomial (Fin 2) ℤ) (X 1)
    apply_fun pderiv i at eq
    fin_cases i <;> simpa [mul_sub] using eq
  have chain : D (carry p a b) = (a ^ (p - 1) - (a + b) ^ (p - 1)) * D a +
      (b ^ (p - 1) - (a + b) ^ (p - 1)) * D b := by
    simpa [pderiv_eq, map_carry] using
      (D.restrictScalars ℤ).map_aeval_eq_sum_pderiv ![a, b] (carry p (X 0) (X 1))
  rw [chain, map_add]
  ring

theorem ghostComponent_one (x : WittVector p R) :
    ghostComponent 1 x = x.coeff 0 ^ p + p * x.coeff 1 := by
  simp [ghostComponent_apply, add_comm]

theorem add_coeff_one_eq_add_carry (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + carry p (x.coeff 0) (y.coeff 0) := by
  have over_int (x y : WittVector p (MvPolynomial R ℤ)) :
      (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + carry p (x.coeff 0) (y.coeff 0) := by
    have ghost := map_add (ghostComponent 1) x y
    simp only [ghostComponent_one, add_coeff_zero] at ghost
    apply mul_left_cancel₀ (NeZero.natCast_ne p _)
    linear_combination ghost - natCast_mul_carry (p := p) (x.coeff 0) (y.coeff 0)
  obtain ⟨x, rfl⟩ := map_surjective (p := p) _ (counit_surjective R) x
  obtain ⟨y, rfl⟩ := map_surjective (p := p) _ (counit_surjective R) y
  rw [← map_add, map_coeff, over_int]
  simp [map_carry]

theorem carry_add_carry (a b c : R) :
    carry p a (b + c) + carry p b c = carry p a b + carry p (a + b) c := by
  have assoc := congr(($(add_assoc (teichmuller p a) (teichmuller p b) (teichmuller p c))).coeff 1)
  simp only [add_coeff_one_eq_add_carry, add_coeff_zero, teichmuller_coeff_zero] at assoc
  linear_combination -assoc

omit [Fact p.Prime] in
theorem valuation_carry_le {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ) {a b : R} {γ : Γ} (ha : v a ≤ γ) (hb : v b ≤ γ) :
    v (carry p a b) ≤ γ ^ p := by
  refine (v.map_neg _).trans_le (v.map_sum_le fun i hi ↦ ?_)
  grw [map_mul, map_mul, map_pow, map_pow, ha, hb, (v.mem_integer_iff _).1 (natCast_mem _ _),
    one_mul, ← pow_add, Nat.add_sub_cancel' (Finset.mem_Ioo.1 hi).2.le]

theorem mul_coeff_one [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  obtain ⟨f, formula⟩ := nth_mul_coeff p R 0
  have first (x : WittVector p R) : truncateFun 1 (teichmuller p (x.coeff 0)) = truncateFun 1 x := by
    ext i
    simp
  have zero : f (truncateFun 1 x) (truncateFun 1 y) = 0 := by
    simpa [← map_mul, first] using
      (formula (teichmuller p (x.coeff 0)) (teichmuller p (y.coeff 0))).symm
  simp [formula, zero, mul_comm, add_comm]

variable {K S σ : Type*} [CommRing K] [CommRing S] (f g : MvPolynomial σ (WittVector p K))

theorem coeff_zero_eval₂ [Algebra K S] (z : σ → WittVector p S) :
    (eval₂ (map (algebraMap K S)) z f).coeff 0 =
      aeval (fun l ↦ (z l).coeff 0) (f.map constantCoeff) := by
  rw [← constantCoeff_apply, eval₂_comp_left, aeval_def, eval₂_map]
  rfl

def coeffOneAtTeichmuller : MvPolynomial σ K :=
  (eval₂ (map (algebraMap K _)) (fun l ↦ teichmuller p (X l)) f).coeff 1

theorem coeffOneAtTeichmuller_add :
    coeffOneAtTeichmuller (f + g) = coeffOneAtTeichmuller f + coeffOneAtTeichmuller g +
      carry p (f.map constantCoeff) (g.map constantCoeff) := by
  simp [coeffOneAtTeichmuller, add_coeff_one_eq_add_carry, coeff_zero_eval₂, -algebraMap_eq]

theorem coeffOneAtTeichmuller_mul_X [CharP K p] (l : σ) :
    coeffOneAtTeichmuller (f * X l) = X l ^ p * coeffOneAtTeichmuller f := by
  simp [coeffOneAtTeichmuller, mul_coeff_one]

variable [Fintype σ] [Algebra K S] [CharP S p]

theorem sum_pderiv_mul_X_pow_mul (ev : MvPolynomial σ K →ₐ[K] S) (a : σ → S) (P : MvPolynomial σ K)
    (k : σ) :
    ∑ l, ev (pderiv l (P * X k)) ^ p * a l =
      ev (X k) ^ p * ∑ l, ev (pderiv l P) ^ p * a l + ev P ^ p * a k := by
  classical
  have leibniz (l) : ev (pderiv l (P * X k)) ^ p =
      ev (X k) ^ p * ev (pderiv l P) ^ p + if k = l then ev P ^ p else 0 := by
    by_cases eq : k = l <;> simp [eq, add_pow_char, mul_pow, add_comm]
  simp only [leibniz]
  simp [add_mul, sum_add_distrib, mul_sum, mul_assoc]

variable [CharP K p]

theorem coeff_one_eval₂ (z : σ → WittVector p S) :
    (eval₂ (map (algebraMap K S)) z f).coeff 1 =
      aeval (fun l ↦ (z l).coeff 0) (coeffOneAtTeichmuller f) + ∑ l, aeval (fun l ↦ (z l).coeff 0)
        (pderiv l (f.map constantCoeff)) ^ p * (z l).coeff 1 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [coeffOneAtTeichmuller, NeZero.ne p]
  | add f g hf hg =>
    rw [eval₂_add, add_coeff_one_eq_add_carry, hf, hg, coeff_zero_eval₂, coeff_zero_eval₂]
    simp only [coeffOneAtTeichmuller_add, map_add, map_carry, add_pow_char, add_mul,
      sum_add_distrib]
    ring
  | mul_X f k hf =>
    rw [eval₂_mul, eval₂_X, mul_coeff_one, hf, coeff_zero_eval₂, map_mul, map_X,
      sum_pderiv_mul_X_pow_mul]
    simp only [coeffOneAtTeichmuller_mul_X, map_mul, map_pow, aeval_X]
    ring

theorem derivation_coeffOneAtTeichmuller (D : Derivation K S S) (x : σ → S) :
    D (aeval x (coeffOneAtTeichmuller f)) + aeval x (f.map constantCoeff) ^ (p - 1) *
        D (aeval x (f.map constantCoeff)) =
      ∑ l, aeval x (pderiv l (f.map constantCoeff)) ^ p * (x l ^ (p - 1) * D (x l)) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [coeffOneAtTeichmuller, NeZero.ne p]
  | add f g hf hg =>
    simp only [coeffOneAtTeichmuller_add, map_add, map_carry, derivation_carry, add_pow_char,
      add_mul, sum_add_distrib]
    linear_combination hf + hg
  | mul_X f k hf =>
    have leibniz (c a y : S) : D (y ^ p * c) + (a * y) ^ (p - 1) * D (a * y) =
        y ^ p * (D c + a ^ (p - 1) * D a) + a ^ p * (y ^ (p - 1) * D y) := by
      have constant : D (y ^ p) = 0 := by simp
      rw [D.leibniz, D.leibniz, constant, ← pow_sub_one_mul (NeZero.ne p) y,
        ← pow_sub_one_mul (NeZero.ne p) a]
      ring
    rw [map_mul, map_X, sum_pderiv_mul_X_pow_mul, ← hf, coeffOneAtTeichmuller_mul_X]
    simpa only [map_mul, map_pow, aeval_X] using leibniz _ _ (x k)

end WittVector
