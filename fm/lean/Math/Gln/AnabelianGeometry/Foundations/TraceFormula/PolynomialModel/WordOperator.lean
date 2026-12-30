import Gln.AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.PowerCongruence

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace WordOperatorPolynomial

open Polynomial FrobeniusPowerCongruence

variable {R : Type} [CommRing R]

def fp (c : R) (x : Fin 3 → ℕ) : R[X] := X ^ x 0 * (X - 1) ^ x 1 * (X - C c) ^ x 2

def BranchPolynomialPow (c : R) (P : ℕ) (x : Fin 3 → ℕ) : R[X] := fp c x ^ P

theorem Hp_add (c : R) (P : ℕ) (x y : Fin 3 → ℕ) : BranchPolynomialPow c P (x + y) = BranchPolynomialPow c P x * BranchPolynomialPow c P y := by
  unfold BranchPolynomialPow fp
  simp only [Pi.add_apply, pow_add]
  ring

theorem Hp_eq (c : R) (P : ℕ) (x : Fin 3 → ℕ) :
    BranchPolynomialPow c P x = X ^ (x 0 * P) * (X - 1) ^ (x 1 * P) * (X - C c) ^ (x 2 * P) := by
  unfold BranchPolynomialPow fp
  rw [mul_pow, mul_pow, pow_mul, pow_mul, pow_mul]

theorem expand_Hp {q P : ℕ} (c : R) (h1 : (X ^ q - 1 : R[X]) ^ P = (X - 1) ^ (q * P))
    (hc : (X ^ q - C c : R[X]) ^ P = (X - C c) ^ (q * P)) (x : Fin 3 → ℕ) :
    expand R q (BranchPolynomialPow c P x) = BranchPolynomialPow c P (fun w => q * x w) := by
  have e1 : (X ^ q - 1 : R[X]) ^ (x 1 * P) = (X - 1) ^ (q * x 1 * P) := by
    rw [mul_comm (x 1) P, pow_mul, h1, ← pow_mul]; congr 1; ring
  have e2 : (X ^ q - C c : R[X]) ^ (x 2 * P) = (X - C c) ^ (q * x 2 * P) := by
    rw [mul_comm (x 2) P, pow_mul, hc, ← pow_mul]; congr 1; ring
  rw [Hp_eq, Hp_eq, map_mul, map_mul, map_pow, map_pow, map_pow, expand_X, map_sub, map_sub,
    expand_X, map_one, expand_C, e1, e2, ← pow_mul]
  congr 3; ring

theorem expand_pow_Hp {q P : ℕ} (c : R) (h1 : (X ^ q - 1 : R[X]) ^ P = (X - 1) ^ (q * P))
    (hc : (X ^ q - C c : R[X]) ^ P = (X - C c) ^ (q * P)) (r : ℕ) (x : Fin 3 → ℕ) :
    expand R (q ^ r) (BranchPolynomialPow c P x) = BranchPolynomialPow c P (fun w => q ^ r * x w) := by
  induction r generalizing x with
  | zero => simp [expand_one]
  | succ r ih =>
    rw [pow_succ, expand_mul, expand_Hp c h1 hc, ih]
    congr 1; funext w; ring

theorem mul_contract {q P : ℕ} (hq : q ≠ 0) (c : R) (h1 : (X ^ q - 1 : R[X]) ^ P = (X - 1) ^ (q * P))
    (hc : (X ^ q - C c : R[X]) ^ P = (X - C c) ^ (q * P)) (r : ℕ) (x : Fin 3 → ℕ) (Y : R[X]) :
    BranchPolynomialPow c P x * contract (q ^ r) Y = contract (q ^ r) (BranchPolynomialPow c P (fun w => q ^ r * x w) * Y) := by
  rw [← expand_pow_Hp c h1 hc, contract_expand_mul (pow_ne_zero _ hq)]

theorem contract_one' (f : R[X]) : contract 1 f = f := by
  ext n; simp [coeff_contract]

theorem Hp_zero (c : R) (P : ℕ) : BranchPolynomialPow c P 0 = 1 := by
  simp [BranchPolynomialPow, fp]

def xr {Sg : Type} (q : ℕ) (ev : Sg → Fin 3 → ℕ) : List Sg → Fin 3 → ℕ
  | [] => 0
  | d :: u => fun w => ev d w + q * xr q ev u w

theorem foldl_mul {Sg : Type} (T : Sg → Module.End R R[X]) (u : List Sg) (B : Module.End R R[X]) :
    u.foldl (fun B d => T d * B) B = u.foldl (fun B d => T d * B) 1 * B := by
  induction u generalizing B with
  | nil => simp
  | cons d u ih => rw [List.foldl_cons, List.foldl_cons, ih, ih (T d * 1), mul_one, mul_assoc]

variable {Sg : Type} {q P : ℕ} {c : R} {T : Sg → Module.End R R[X]} {ev : Sg → Fin 3 → ℕ}

theorem word (hq : q ≠ 0) (h1 : (X ^ q - 1 : R[X]) ^ P = (X - 1) ^ (q * P))
    (hc : (X ^ q - C c : R[X]) ^ P = (X - C c) ^ (q * P))
    (hT : ∀ d Y, T d Y = contract q (BranchPolynomialPow c P (ev d) * Y)) (u : List Sg) (Y : R[X]) :
    (u.foldl (fun B d => T d * B) 1) Y = contract (q ^ u.length) (BranchPolynomialPow c P (xr q ev u) * Y) := by
  induction u generalizing Y with
  | nil => simp [xr, Hp_zero, contract_one']
  | cons d u ih =>
    rw [List.foldl_cons, foldl_mul, mul_one, Module.End.mul_apply, ih, hT,
      ← pow_one q, mul_contract hq c h1 hc 1, pow_one, contract_contract (pow_ne_zero _ hq) hq,
      ← mul_assoc, ← Hp_add, List.length_cons, pow_succ' q]
    congr 3
    funext w
    simp [xr]
    ring

theorem word_pow (hq : q ≠ 0) (h1 : (X ^ q - 1 : R[X]) ^ P = (X - 1) ^ (q * P))
    (hc : (X ^ q - C c : R[X]) ^ P = (X - C c) ^ (q * P))
    (hT : ∀ d Y, T d Y = contract q (BranchPolynomialPow c P (ev d) * Y)) (u : List Sg) (m : ℕ) (Y : R[X]) :
    ((u.foldl (fun B d => T d * B) 1) ^ m) Y = contract (q ^ (u.length * m))
      (BranchPolynomialPow c P (fun w => xr q ev u w * ∑ j ∈ Finset.range m, (q ^ u.length) ^ j) * Y) := by
  induction m generalizing Y with
  | zero => simp [BranchPolynomialPow, fp, contract_one']
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih, word hq h1 hc hT, mul_contract hq c h1 hc,
      contract_contract (pow_ne_zero _ hq) (pow_ne_zero _ hq), ← mul_assoc, ← Hp_add, ← pow_add,
      show u.length * (m + 1) = u.length + u.length * m by ring]
    congr 3
    funext w
    simp only [Pi.add_apply, Finset.sum_range_succ', pow_succ, ← Finset.sum_mul]
    ring

end WordOperatorPolynomial
end Hzk
end G
end PadicSections
