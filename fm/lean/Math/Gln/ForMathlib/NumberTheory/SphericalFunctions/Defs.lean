import Gln.ForMathlib.Complements
import Gln.ForMathlib.AlgebraicGeometry.FlagVarieties.LeadingMinors.Defs

open Finset MvPolynomial Matrix

noncomputable section

namespace Science.SphericalFunctions

section HallLittlewood

variable {A : Type*} [CommRing A] {n : ℕ}

def qFactorial (t : A) (m : ℕ) : A := ∏ i ∈ range m, ∑ j ∈ range (i + 1), t ^ j

def stabilizerFactor {α : Type*} [DecidableEq α] (t : A) (l : Fin n → α) : A :=
  ∏ k ∈ univ.image l, qFactorial t #{i | l i = k}

def hallLittlewoodNumerator (t : A) (l : Fin n → ℕ) : MvPolynomial (Fin n) A :=
  ∑ w : Equiv.Perm (Fin n),
    Equiv.Perm.sign w • rename w ((∏ i, X i ^ l i) * ∏ i, ∏ j ∈ Ioi i, (X i - C t * X j))

def hallLittlewood (t : A) (l : Fin n → ℕ) : MvPolynomial (Fin n) A :=
  map (Polynomial.aeval t : Polynomial ℤ →ₐ[ℤ] A).toRingHom
    (Function.invFun
      (fun P => C (stabilizerFactor Polynomial.X l) * (∏ i, ∏ j ∈ Ioi i, (X i - X j)) * P)
      (hallLittlewoodNumerator Polynomial.X l))

variable (A) in
def schurPolynomial (l : Fin n → ℕ) : MvPolynomial (Fin n) A := hallLittlewood 0 l

def hallLittlewoodLaurent (t : A) (l : Fin n → ℤ) (z : Fin n → Aˣ) : A :=
  ((∏ i, z i) ^ (-∑ i, |l i|) : Aˣ) *
    eval (fun i => (z i : A)) (hallLittlewood t fun i => (l i + ∑ j, |l j|).toNat)

def schurLaurent (l : Fin n → ℤ) (z : Fin n → Aˣ) : A := hallLittlewoodLaurent 0 l z

def hallLittlewoodP (n : ℕ) (t : A) (μ : YoungDiagram) : MvPolynomial (Fin n) A :=
  if μ.colLen 0 ≤ n then hallLittlewood t fun i => μ.rowLen i else 0

def hallLittlewoodB (t : A) (μ : YoungDiagram) : A :=
  ∏ k ∈ μ.rowLens.toFinset, ∏ i ∈ range (μ.rowLens.count k), (1 - t ^ (i + 1))

def hallLittlewoodQ (n : ℕ) (t : A) (μ : YoungDiagram) : MvPolynomial (Fin n) A :=
  C (hallLittlewoodB t μ) * hallLittlewoodP n t μ

end HallLittlewood

section Hecke

variable {G A : Type*} [Group G]

def heckeOperator [AddCommMonoid A] (H : Subgroup G) (g : G) (W : G → A) (x : G) : A :=
  ∑ᶠ y ∈ MulAction.orbit H (g : G ⧸ H), W (x * y.out)

end Hecke

section GeneralLinear

variable (R K : Type*) [CommRing R] [Field K] [Algebra R K] {n : ℕ}

def maximalCompact (n : ℕ) : Subgroup (GL (Fin n) K) :=
  (GeneralLinearGroup.map (algebraMap R K)).range

def upperUnipotent (n : ℕ) : Subgroup (GL (Fin n) K) where
  carrier := {u | FlagVarieties.IsUnitriangular u.1}
  one_mem' := ⟨blockTriangular_one, fun i => one_apply_eq i⟩
  mul_mem' {u v} hu hv := ⟨hu.1.mul hv.1, fun i => by
    rw [Units.val_mul, mul_apply, sum_eq_single i (fun j _ hj => ?_) (by simp), hu.2, hv.2, mul_one]
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hu.1 h, zero_mul]
    · rw [hv.1 h, mul_zero]⟩
  inv_mem' {u} hu := by
    let _ : Invertible u.1 := u.invertible
    have h : (u⁻¹).1.BlockTriangular id := by
      rw [coe_units_inv]
      exact blockTriangular_inv_of_blockTriangular hu.1
    refine ⟨h, fun i => ?_⟩
    have h₁ := congrFun (congrFun u.inv_mul i) i
    rw [mul_apply, sum_eq_single i (fun j _ hj => ?_) (by simp), hu.2, mul_one, one_apply_eq] at h₁
    · exact h₁
    rcases lt_or_gt_of_ne hj with h' | h'
    · rw [h h', zero_mul]
    · rw [hu.1 h', mul_zero]

variable {K}

def IsUniformizer (ϖ : Kˣ) : Prop := ∃ π : R, Irreducible π ∧ algebraMap R K π = ϖ

def torus (ϖ : Kˣ) (l : Fin n → ℤ) : GL (Fin n) K where
  val := diagonal fun i => (ϖ ^ l i : Kˣ)
  inv := diagonal fun i => ((ϖ ^ l i)⁻¹ : Kˣ)
  val_inv := by rw [diagonal_mul_diagonal, ← diagonal_one]; simp only [Units.mul_inv]
  inv_val := by rw [diagonal_mul_diagonal, ← diagonal_one]; simp only [Units.inv_mul]

def twoRho (l : Fin n → ℤ) : ℤ := ∑ i : Fin n, l i * ((n : ℤ) - 1 - 2 * (i : ℕ))

def sqrtCard [IsLocalRing R] : ℂ := (√(Nat.card (IsLocalRing.ResidueField R)) : ℝ)

def iwasawaExponent (ϖ : Kˣ) (g : GL (Fin n) K) : Fin n → ℤ :=
  Classical.epsilon fun m =>
    ∃ u ∈ upperUnipotent K n, ∃ k ∈ maximalCompact R K n, g = u * torus ϖ m * k

def IsWhittaker (ψ : AddChar K ℂ) (W : GL (Fin n) K → ℂ) : Prop :=
  ∀ u ∈ upperUnipotent K n, ∀ k ∈ maximalCompact R K n, ∀ g,
    W (u * g * k) = ψ (∑ i : Fin n, ∑ j : Fin n with j.val = i.val + 1, u.1 i j) * W g

variable [IsLocalRing R] {A : Type*} [CommRing A] [Algebra ℂ A]

def IsHeckeEigenfunction (ϖ : Kˣ) (z : Fin n → Aˣ) (W : GL (Fin n) K → A) : Prop :=
  ∀ r, 1 ≤ r → r ≤ n → ∀ g,
    heckeOperator (maximalCompact R K n) (torus ϖ fun i => if (i : ℕ) < r then 1 else 0) W g =
      sqrtCard R ^ (r * (n - r)) • (eval (fun i => (z i : A)) (esymm (Fin n) A r) * W g)

def sphericalVector (ϖ : Kˣ) (z : Fin n → Aˣ) (g : GL (Fin n) K) : A :=
  sqrtCard R ^ (-twoRho (iwasawaExponent R ϖ g)) • ((∏ i, z i ^ iwasawaExponent R ϖ g i : Aˣ) : A)

def sphericalFunction (ϖ : Kˣ) (z : Fin n → Aˣ) (g : GL (Fin n) K) : A :=
  (Nat.card (MulAction.orbit (maximalCompact R K n) (g : _ ⧸ maximalCompact R K n)) : ℂ)⁻¹ •
    heckeOperator (maximalCompact R K n) g (sphericalVector R ϖ z) 1

end GeneralLinear

end Science.SphericalFunctions
