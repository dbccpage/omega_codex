import Gln.GaussianModel.ArthurParameters.Statement.Group
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Nilpotent.Exp

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix
open scoped Nat
variable {n R S M : Type} [CommRing R] [CommRing S] [AddCommGroup M]

def Homog (d : n → M) (μ : M) (X : Matrix n n R) : Prop := ∀ a b, X a b ≠ 0 → d a - d b = μ

namespace Homog
variable {d : n → M} {μ μ' : M} {X Y : Matrix n n R}
theorem eq_zero (h : Homog d μ X) {a b} (ne : d a - d b ≠ μ) : X a b = 0 := not_not.1 (mt (h a b) ne)
theorem map (h : Homog d μ X) (f : R →+* S) : Homog d μ (X.map f) := fun a b ne => h a b fun e => ne (by simp [e])
theorem sub (h : Homog d μ X) (k : Homog d μ Y) : Homog d μ (X - Y) := fun a b => not_imp_comm.1 fun ne => by simp [h.eq_zero ne, k.eq_zero ne]
theorem diagonal [DecidableEq n] (z : n → R) : Homog d 0 (diagonal z) := fun a b ne => by by_cases e : a = b <;> simp_all

variable [Fintype n]
theorem mul (h : Homog d μ X) (k : Homog d μ' Y) : Homog d (μ + μ') (X * Y) := fun a b ne => by
  obtain ⟨c, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  rw [← h a c (left_ne_zero_of_mul ne), ← k c b (right_ne_zero_of_mul ne)]; abel

variable [DecidableEq n]
theorem pow (h : Homog d μ X) (k : ℕ) : Homog d (k • μ) (X ^ k) := by
  induction k with
  | zero => rw [zero_smul]; exact diagonal _
  | succ k ih => rw [succ_nsmul, pow_succ]; exact ih.mul h

theorem isNilpotent {d : n → ℤ} (h : Homog d 2 X) : IsNilpotent X := by
  obtain ⟨k, l⟩ := Finite.exists_le fun p : n × n => (d p.1 - d p.2).natAbs
  exact ⟨k + 1, ext fun a b => (h.pow _).eq_zero (by have := l (a, b); simp only [nsmul_eq_mul] at *; omega)⟩

theorem lie {d : n → ℤ} {k : ℤ} (h : Homog d k X) : Matrix.diagonal (fun a => (d a : R)) * X - X * Matrix.diagonal (fun a => (d a : R)) = k • X := by
  ext a b
  by_cases e : X a b = 0
  · simp [e]
  · simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, ← h a b e]; simp [zsmul_eq_mul]; ring
end Homog

variable [Fintype n] [DecidableEq n] {X Y : Matrix n n ℤ}

variable (R) in
def intMap : Matrix n n ℤ →+* Matrix n n R := (Int.castRingHom R).mapMatrix

@[simp] theorem intMap_apply (a b) : intMap R X a b = X a b := rfl
@[simp] theorem intMap_int : intMap ℤ X = X := rfl
theorem intMap_injective [CharZero R] : Function.Injective (intMap (n := n) R) := map_injective Int.cast_injective

structure Divided (X : Matrix n n ℤ) : Prop where
  nil : IsNilpotent X
  dvd (k a b) : (k ! : ℤ) ∣ (X ^ k) a b

def dpow (X : Matrix n n ℤ) (k : ℕ) : Matrix n n ℤ := (X ^ k).map (· / (k ! : ℤ))

theorem exp_def (c : R) : exp X c = ∑ k ∈ Finset.range (Fintype.card n), c ^ k • intMap R (dpow X k) := rfl
theorem exp_apply (c : R) (a b) : exp X c a b = ∑ k ∈ Finset.range (Fintype.card n), c ^ k * dpow X k a b := by simp [exp_def, Matrix.sum_apply]
@[simp] theorem dpow_zero : dpow X 0 = 1 := by ext; simp [dpow]
@[simp] theorem dpow_one : dpow X 1 = X := by ext; simp [dpow]

theorem Homog.dpow {d : n → M} {μ} (h : Homog d μ X) (k : ℕ) : Homog d (k • μ) (dpow X k) := fun a b ne =>
  h.pow k a b fun e => ne (by simp [Chevalley.dpow, e])

theorem Homog.exp {d : n → M} (h : Homog d 0 X) (c : R) : Homog d 0 (exp X c) := fun a b => not_imp_comm.1 fun ne => by
  simp [exp_apply, fun k => (h.dpow k).eq_zero (a := a) (b := b) (by simpa)]

@[simp] theorem map_exp (f : R →+* S) (c : R) : (exp X c).map f = exp X (f c) := by ext; simp [exp_apply]

@[simp] theorem exp_zero : exp X (0 : R) = 1 := by
  cases isEmpty_or_nonempty n
  · exact Subsingleton.elim _ _
  · rw [exp_def, Finset.sum_eq_single 0] <;> simp +contextual

theorem diagonal_mul_exp {z : n → Rˣ} {u : Rˣ} (h : ∀ a b, X a b ≠ 0 → z a = u * z b) (c : R) :
    diagonal (fun a => (z a).1) * exp X c = exp X (u * c) * diagonal fun a => (z a).1 := by
  have : Homog (fun a => Additive.ofMul (z a)) (.ofMul u) X := fun a b ne => by simp [h a b ne]
  ext a b
  simp only [diagonal_mul, mul_diagonal, exp_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => if e : dpow X k a b = 0 then by simp [e] else ?_
  rw [show z a = u ^ k * z b from sub_eq_iff_eq_add.1 (this.dpow k a b e)]
  simp; ring

theorem isNilpotent_ad {A : Type} [Ring A] [Algebra ℚ A] {X : A} (h : IsNilpotent X) :
    IsNilpotent (LinearMap.mulLeft ℚ X + LinearMap.mulRight ℚ (-X)) :=
  (LinearMap.commute_mulLeft_right _ _).isNilpotent_add (by simpa) (by simpa)

theorem exp_ad {A : Type} [Ring A] [Algebra ℚ A] {X : A} (h : IsNilpotent X) (Y : A) :
    IsNilpotent.exp (LinearMap.mulLeft ℚ X + LinearMap.mulRight ℚ (-X)) Y = IsNilpotent.exp X * Y * IsNilpotent.exp (-X) := by
  obtain ⟨⟨k, e⟩, l, f⟩ := And.intro h h.neg
  have p : LinearMap.mulLeft ℚ X ^ k = 0 := by simp [e]
  have q : LinearMap.mulRight ℚ (-X) ^ l = 0 := by simp [f]
  rw [IsNilpotent.exp_add_of_commute (LinearMap.commute_mulLeft_right _ _) ⟨k, p⟩ ⟨l, q⟩, mul_assoc, Module.End.mul_apply,
    IsNilpotent.exp_eq_sum p, IsNilpotent.exp_eq_sum e, LinearMap.sum_apply, Finset.sum_mul]
  simp [IsNilpotent.exp_eq_sum q, IsNilpotent.exp_eq_sum f, Finset.mul_sum]

namespace Divided
variable (h : Divided X)
include h

theorem smul_dpow (k) : (k ! : ℤ) • dpow X k = X ^ k := by ext a b; exact Int.mul_ediv_cancel' (h.dvd k a b)

theorem pow_card : X ^ Fintype.card n = 0 := by
  simpa [sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent h.nil).eq_zero] using X.aeval_self_charpoly

theorem neg : Divided (-X) := ⟨h.nil.neg, fun k a b => by
  rw [← neg_one_smul ℤ X, smul_pow]; exact (h.dvd k a b).mul_left _⟩

theorem exp_eq [Algebra ℚ R] (c : R) : exp X c = IsNilpotent.exp (c • intMap R X) := by
  rw [IsNilpotent.exp_eq_sum (k := Fintype.card n) (by simp [smul_pow, ← map_pow, h.pow_card]), exp_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_pow, ← map_pow, ← h.smul_dpow, map_zsmul, smul_comm _ (c ^ k), ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
  simp [k.factorial_ne_zero]

theorem exp_add (c d : R) : exp X (c + d) = exp X c * exp X d := by
  suffices ∀ c d : MvPolynomial R ℤ, exp X (c + d) = exp X c * exp X d by
    simpa only [Matrix.map_mul, map_exp, map_add, MvPolynomial.eval₂Hom_X', id] using
      congr(($(this (.X c) (.X d))).map (MvPolynomial.eval₂Hom (Int.castRingHom R) id))
  intro c d
  apply map_injective (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)
  simp only [Matrix.map_mul, map_exp, map_add, h.exp_eq, add_smul]
  exact IsNilpotent.exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _) ((h.nil.map _).smul _) ((h.nil.map _).smul _)

theorem semiconj (k : Divided Y) {g : Matrix n n ℤ} {u : ℤ} (e : SemiconjBy g X (u • Y)) (c : R) :
    intMap R g * exp X c = exp Y (u * c) * intMap R g := by
  have (j : ℕ) : g * dpow X j = u ^ j • (dpow Y j * g) := smul_right_injective _ (r := (j ! : ℤ)) (by simp [j.factorial_ne_zero]) <| by
    simpa only [smul_pow, ← h.smul_dpow, ← k.smul_dpow, mul_smul_comm, smul_mul_assoc, smul_comm (u ^ j)] using (e.pow_right j).eq
  simp only [exp_def, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← map_mul, this, map_zsmul]
  exact Finset.sum_congr rfl fun j _ => by module

theorem exp_neg (c : R) : exp (-X) c = exp X (-c) := by simpa using h.neg.semiconj h (g := 1) (u := -1) (by simp) c

theorem exp_mul {Z W} (p : X * Y - Y * X = Z) (q : X * Z - Z * X = W + W) (r : X * W - W * X = 0) : SemiconjBy (exp X 1) Y (Y + Z + W) := by
  apply intMap_injective (R := ℚ)
  have nil := h.nil.map (intMap ℚ)
  have e : intMap ℚ (exp X 1) = IsNilpotent.exp (intMap ℚ X) := (map_exp (Int.castRingHom ℚ) 1).trans (by simp [h.exp_eq])
  have ad := exp_ad nil (intMap ℚ Y)
  set D := LinearMap.mulLeft ℚ (intMap ℚ X) + LinearMap.mulRight ℚ (-intMap ℚ X)
  have d (Y) : D (intMap ℚ Y) = intMap ℚ (X * Y - Y * X) := by simp [D, sub_eq_add_neg]
  have : IsNilpotent.exp D (intMap ℚ Y) = intMap ℚ (Y + Z + W) := by
    refine (IsNilpotent.exp_smul_eq_sum (a := D) (m := intMap ℚ Y) (k := 3) ?_ (isNilpotent_ad nil)).trans ?_
    · change D (D (D _)) = 0
      simp only [d, p, q, map_add, r, map_zero, add_zero]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_succ, pow_zero, Module.End.smul_def, Module.End.mul_apply,
        Module.End.one_apply, d, p, q, map_add]
      simp; module
  rw [map_mul, map_mul, e, ← this, ad, mul_assoc _ (IsNilpotent.exp (-_)), nil.exp_neg_mul_exp_self, mul_one]

end Divided
end ArthurParameters.Chevalley
