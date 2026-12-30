import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.BoundedSeries
import Gln.ForMathlib.Compatibility.ShortNames
noncomputable section
namespace ArtinSoluble.L.Op.EllipticFunctions.Ser

section
open Polynomial
variable {R A : Type} [CommRing R] [CommRing A] [IsDomain A] {P Q : R[X]} {d e : ℕ} {a b : R}

def Head (d : ℕ) (P : R[X]) (a : R) : Prop := P.natDegree ≤ d ∧ P.coeff d = a

theorem Head.add (h : Head d P a) (k : Head d Q b) : Head d (P + Q) (a + b) :=
  ⟨natDegree_add_le_of_degree_le h.1 k.1, by simp [h.2, k.2]⟩

theorem Head.smul (h : Head d P a) (b : R) : Head d (C b * P) (b * a) := ⟨(natDegree_C_mul_le _ _).trans h.1, by simp [h.2]⟩

theorem Head.sub (h : Head d P a) (k : Head d Q b) : Head d (P - Q) (a - b) := by simpa [sub_eq_add_neg] using h.add (k.smul (-1))

theorem Head.mul (h : Head d P a) (k : Head e Q b) : Head (d + e) (P * Q) (a * b) :=
  ⟨natDegree_mul_le_of_le h.1 k.1, by rw [coeff_mul_add_eq_of_natDegree_le h.1 k.1, h.2, k.2]⟩

theorem Head.cast (h : Head d P a) (c : a = b) (i : d = e := by ring) (j : P = Q := by ring) : Head e Q b := i ▸ j ▸ c ▸ h

theorem Head.div (h : Head (d + 1) (X * P) a) : Head d P a :=
  ⟨natDegree_le_iff_coeff_eq_zero.2 fun n hn => by simpa using natDegree_le_iff_coeff_eq_zero.1 h.1 (n + 1) (by omega),
    by simpa using h.2⟩

theorem Head.sq (h : Head (d + 1) P 0) : Head (2 * d + 1) (P ^ 2) 0 :=
  have : (P ^ 2).natDegree ≤ 2 * d := natDegree_pow_le_of_le 2 (natDegree_le_pred h.1 h.2)
  ⟨by omega, coeff_eq_zero_of_natDegree_lt (by omega)⟩

theorem Head.monic (h : Head d P 1) : P.Monic := monic_of_natDegree_le_of_coeff_eq_one d h.1 h.2

structure IsMontgomeryLadderShape (n : ℕ) (P Q : R[X]) : Prop where
  num0 : P.eval 0 = n ^ 2
  den0 : Q.eval 0 = 1
  num : Head (n ^ 2) (X * P) (if Even n then 0 else 1)
  den : Head (n ^ 2) Q (if Even n then 1 else 0)

theorem ladder (φ : R[X] →+* A) (a : R) (x : ℕ → A) (h1 : x 1 = φ X) (h0 : φ X ≠ 0)
    (ev : ∀ n, x (2 * n) * (1 - x n ^ 2) ^ 2 = 4 * x n * (1 + φ (C a) * x n + x n ^ 2))
    (od : ∀ n, x (2 * n + 1) * φ X * (1 - x (n + 1) * x n) ^ 2 = (x (n + 1) - x n) ^ 2) (n : ℕ) (hn : n ≠ 0) :
    ∃ P Q, IsMontgomeryLadderShape n P Q ∧ φ (X * P) = x n * φ Q := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  obtain rfl | n1 := eq_or_ne n 1
  · exact ⟨1, 1, by constructor <;> simp [Head, natDegree_X_le, coeff_one], by simp [h1]⟩
  obtain ⟨n, rfl | rfl⟩ := n.even_or_odd' <;> obtain ⟨P, Q, ⟨p0, q0, p, q⟩, e⟩ := ih n (by omega) (by omega) <;> rw [map_mul] at e
  · refine ⟨P * (C 4 * Q * (Q ^ 2 + C a * (X * P) * Q + (X * P) ^ 2)), (Q ^ 2 - (X * P) ^ 2) ^ 2,
      ⟨by simp [p0, q0]; ring, by simp [q0], ?_, ?_⟩, ?_⟩
    · exact (p.mul ((q.smul 4).mul (((q.mul q).add ((p.smul a).mul q)).add (p.mul p)))).cast (by by_cases h : Even n <;> simp [h])
    · have := (q.mul q).sub (p.mul p)
      exact (this.mul this).cast (by by_cases h : Even n <;> simp [h])
    · rw [← mul_assoc X]
      simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, e]
      linear_combination -φ Q ^ 4 * ev n
  · obtain ⟨P', Q', ⟨p0', q0', p', q'⟩, e'⟩ := ih (n + 1) (by omega) (by omega)
    rw [map_mul] at e'
    refine ⟨(P' * Q - P * Q') ^ 2, (Q' * Q - X * P' * (X * P)) ^ 2, ⟨by simp [p0, q0, p0', q0']; ring, by simp [q0, q0'], ?_, ?_⟩, ?_⟩
    · have := (p'.mul q).sub (q'.mul p)
      exact .div ((this.mul this).cast (by by_cases h : Even n <;> simp [h, Nat.even_add_one]))
    · have : Head (2 * n * (n + 1) + 1) (Q' * Q - X * P' * (X * P)) 0 :=
        ((q'.mul q).sub (p'.mul p)).cast (by by_cases h : Even n <;> simp [h, Nat.even_add_one])
      exact this.sq.cast (by simp)
    · apply mul_left_cancel₀ h0
      rw [← map_mul, show X * (X * (P' * Q - P * Q') ^ 2) = (X * P' * Q - X * P * Q') ^ 2 by ring]
      simp only [map_mul, map_sub, map_pow, e, e']
      linear_combination -(φ Q * φ Q') ^ 2 * od n

theorem euler_sq {x y u v : R} (hu : u ^ 2 = 1 + a * x ^ 2 + x ^ 4) (hv : v ^ 2 = 1 + a * y ^ 2 + y ^ 4) :
    ((u * v + a * x * y) * (1 + x ^ 2 * y ^ 2) + 2 * x * y * (x ^ 2 + y ^ 2)) ^ 2 =
      (1 - x ^ 2 * y ^ 2) ^ 4 + a * (x * v + y * u) ^ 2 * (1 - x ^ 2 * y ^ 2) ^ 2 + (x * v + y * u) ^ 4 := by
  grind

end

open PowerSeries
variable {K : Type} [Field K] [CharZero K]

structure Jac (a : K) (s : K⟦X⟧) : Prop where
  zero : constantCoeff s = 0
  one : coeff 1 s = 1
  sq : d⁄dX s ^ 2 = 1 + C a * s ^ 2 + s ^ 4

theorem const_deriv (s : K⟦X⟧) : constantCoeff (d⁄dX s) = coeff 1 s := by
  rw [← coeff_zero_eq_constantCoeff, coeff_derivative]; simp

theorem ne_of_const {f : K⟦X⟧} (h : constantCoeff f ≠ 0) : f ≠ 0 := fun e => h (by simp [e])

theorem exists_jac {a : K} {x : K⟦X⟧} (x0 : constantCoeff x = 0) (ne : x ≠ 0)
    (e : d⁄dX x ^ 2 = C 4 * x * (1 + C a * x + x ^ 2)) : ∃ s, Jac a s ∧ x = s ^ 2 := by
  have x1 : coeff 1 x = 0 := by simpa [x0, const_deriv] using congrArg constantCoeff e
  have d0 : d⁄dX x ≠ 0 := fun h => ne (derivative.ext (by simpa) x0)
  have : 2 * d⁄dX (d⁄dX x) = C 4 * (1 + 2 * C a * x + 3 * x ^ 2) := mul_left_cancel₀ d0 <| by
    have := congrArg (PowerSeries.derivative (R := K)) e
    simp at this
    linear_combination this
  have x2 : coeff 2 x = 1 := by
    have := congrArg constantCoeff this
    simp [x0, const_deriv, coeff_derivative, map_ofNat] at this
    linear_combination this / 4
  obtain ⟨y, hy⟩ : X ^ 2 ∣ x := X_pow_dvd_iff.2 fun m hm => by interval_cases m <;> simp [x0, x1]
  obtain ⟨g, g0, rfl⟩ := exists_sqrt y (by simpa [hy, coeff_X_pow_mul'] using x2)
  rw [← mul_pow] at hy
  refine ⟨X * g, ⟨by simp, by simpa, ?_⟩, hy⟩
  generalize X * g = s at hy
  subst hy
  apply mul_left_cancel₀ (mul_ne_zero (ne_of_const (f := C (4 : K)) (by simp)) ne)
  simp only [Derivation.leibniz_pow, map_ofNat, smul_eq_mul, nsmul_eq_mul] at e ⊢
  linear_combination e

namespace Jac
variable {a : K} {s : K⟦X⟧} (J : Jac a s) (f g : K⟦X⟧)
include J

theorem sb_derivative_sq : sb f (d⁄dX s) ^ 2 = 1 + C a * sb f s ^ 2 + sb f s ^ 4 := by simpa using congrArg (sb f) J.sq

theorem const : constantCoeff (d⁄dX s) = 1 := (const_deriv s).trans J.one

theorem second : d⁄dX (d⁄dX s) = C a * s + 2 * s ^ 3 := by
  apply mul_left_cancel₀ (ne_of_const (f := 2 * d⁄dX s) (by simp [J.const, map_ofNat]))
  have := congrArg (PowerSeries.derivative (R := K)) J.sq
  simp at this
  linear_combination this

theorem add : sb (f + g) s * (1 - sb f s ^ 2 * sb g s ^ 2) = sb f s * sb g (d⁄dX s) + sb g s * sb f (d⁄dX s) := by
  obtain ⟨l, hl⟩ := exists_inv s J.zero (by simp [J.one])
  obtain ⟨h, e⟩ : ∃ h, sb h s * (1 - sb f s ^ 2 * sb g s ^ 2) = sb f s * sb g (d⁄dX s) + sb g s * sb f (d⁄dX s) :=
    ⟨sb ((sb f s * sb g (d⁄dX s) + sb g s * sb f (d⁄dX s)) * (1 - sb f s ^ 2 * sb g s ^ 2)⁻¹) l, by
      rw [← substitution_substitution, hl, substitution_X]; simp [J.zero, mul_assoc]⟩
  suffices d⁄dX (f + g) = d⁄dX h by rwa [sb_congr_of_derivative_eq s this]
  have c : (sb f (d⁄dX s) * sb g (d⁄dX s) + C a * sb f s * sb g s) * (1 + sb f s ^ 2 * sb g s ^ 2) +
      2 * sb f s * sb g s * (sb f s ^ 2 + sb g s ^ 2) = sb h (d⁄dX s) * (1 - sb f s ^ 2 * sb g s ^ 2) ^ 2 := by
    refine eq_of_sq ?_ (by simp [J.zero, J.const]) (by simp [J.zero, J.const])
    rw [euler_sq (J.sb_derivative_sq f) (J.sb_derivative_sq g), ← e, mul_pow (sb h (d⁄dX s)), J.sb_derivative_sq]; ring
  apply mul_left_cancel₀ (ne_of_const (f := sb h (d⁄dX s) * (1 - sb f s ^ 2 * sb g s ^ 2) ^ 2) (by simp [J.zero, J.const]))
  have d := congrArg (PowerSeries.derivative (R := K)) e
  simp only [Derivation.leibniz_pow, Derivation.leibniz, Derivation.map_one_eq_zero, map_add, map_sub, smul_eq_mul, nsmul_eq_mul,
    derivative_sb, J.second, map_mul, map_pow, map_ofNat, substitution_C] at d ⊢
  linear_combination -(1 - sb f s ^ 2 * sb g s ^ 2) * d - (d⁄dX f + d⁄dX g) * c -
    2 * sb f s * sb g s * ((sb g s * sb f (d⁄dX s) * d⁄dX f + sb f s * sb g (d⁄dX s) * d⁄dX g) * e +
      sb g s ^ 2 * d⁄dX f * J.sb_derivative_sq f + sb f s ^ 2 * d⁄dX g * J.sb_derivative_sq g)

theorem neg : sb (-f) s = -sb f s ∧ sb (-f) (d⁄dX s) = sb f (d⁄dX s) := by
  obtain ⟨l, hl⟩ := exists_inv s J.zero (by simp [J.one])
  obtain ⟨h, e⟩ : ∃ h, sb h s = -sb f s := ⟨sb (-sb f s) l, by rw [← substitution_substitution, hl, substitution_X]; simp [J.zero]⟩
  have c : sb h (d⁄dX s) = sb f (d⁄dX s) :=
    eq_of_sq (by rw [J.sb_derivative_sq, J.sb_derivative_sq, e]; ring) (by simp [J.const]) (by simp [J.const])
  have d : d⁄dX h = d⁄dX (-f) := mul_left_cancel₀ (ne_of_const (f := sb f (d⁄dX s)) (by simp [J.const]))
    (by simpa [derivative_sb, c] using congrArg (PowerSeries.derivative (R := K)) e)
  exact ⟨sb_congr_of_derivative_eq s d ▸ e, sb_congr_of_derivative_eq _ d ▸ c⟩

theorem ladder {R : Type} [CommRing R] (i : R →+* K) (ha : a ∈ Set.range i) {n : ℕ} (hn : n ≠ 0) : ∃ P Q : Polynomial R,
    IsMontgomeryLadderShape n P Q ∧ ((.X * P : Polynomial R).map i).aeval (s ^ 2) = rescale (n : K) s ^ 2 * (Q.map i).aeval (s ^ 2) := by
  obtain ⟨b, hb⟩ := ha
  let φ := (Polynomial.aeval (R := K) (s ^ 2)).toRingHom.comp (Polynomial.mapRingHom i)
  have φX : φ .X = s ^ 2 := by simp [φ]
  rw [rescale_eq_sb, map_natCast, ← nsmul_eq_mul]
  refine Ser.ladder φ b (fun n => sb (n • X) s ^ 2) (by simp [φX])
    (φX ▸ pow_ne_zero 2 fun e => by simpa [e] using J.one) (fun n => ?_) (fun n => ?_) n hn
  · rw [two_mul, add_smul, show φ (.C b) = C a by simp [φ, hb]]
    generalize (n • X : K⟦X⟧) = f
    linear_combination congrArg (· ^ 2) (J.add f f) + 4 * sb f s ^ 2 * J.sb_derivative_sq f
  · have key (f g) : sb (f + g) s * sb (f + -g) s * (1 - sb f s ^ 2 * sb g s ^ 2) = sb f s ^ 2 - sb g s ^ 2 := by
      apply mul_left_cancel₀ (ne_of_const (f := 1 - sb f s ^ 2 * sb g s ^ 2) (by simp [J.zero]))
      have := congrArg₂ (· * ·) (J.add f g) (J.add f (-g))
      simp only [J.neg] at this
      linear_combination this + sb f s ^ 2 * J.sb_derivative_sq g - sb g s ^ 2 * J.sb_derivative_sq f
    rw [← key, φX, ← add_smul, show n + 1 + n = 2 * n + 1 by ring, show ((n + 1) • X + -(n • X) : K⟦X⟧) = X by module, X_substitution]
    simp only [mul_pow]

end Jac
end ArtinSoluble.L.Op.EllipticFunctions.Ser
