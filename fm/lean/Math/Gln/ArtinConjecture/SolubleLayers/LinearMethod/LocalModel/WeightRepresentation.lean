import Mathlib
noncomputable section
open scoped Nat
namespace ArtinSoluble.L.Loc

def evalMat {N : ℕ} {R : Type} [CommRing R] (g : Matrix (Fin N) (Fin N) R) : MvPolynomial (Fin N × Fin N) ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) fun i => g i.1 i.2

structure Weight (N : ℕ) where
  wt : Fin N → ℤ
  anti : StrictAnti wt
  low : ℤ
  isLeast : IsLeast (Set.range wt) low
  d : Type
  [fintype : Fintype d]
  [decidableEqIndex : DecidableEq d]
  poly : Matrix d d (MvPolynomial (Fin N × Fin N) ℤ)
  poly_one : ∀ (R : Type) [CommRing R], poly.map (evalMat (1 : Matrix (Fin N) (Fin N) R)) = 1
  poly_mul : ∀ (R : Type) [CommRing R] (g h : Matrix (Fin N) (Fin N) R),
    poly.map (evalMat (g * h)) = poly.map (evalMat g) * poly.map (evalMat h)
  indep : LinearIndependent ℤ fun i : d × d => poly i.1 i.2
  hw : Fin N → ℕ
  highestWeightEq : ∀ i, hw i + (low + N - 1) = wt i + (i : ℕ)
  homog : ∀ u v, (poly u v).IsHomogeneous (∑ i, hw i)
  vec : d → ℤ
  vec_ne : vec ≠ 0
  poly_vec : ∀ (R : Type) [CommRing R] (g : Matrix (Fin N) (Fin N) R), g.BlockTriangular id →
    (poly.map (evalMat g)).mulVec (fun u => (vec u : R)) = (∏ i, g i i ^ hw i) • fun u => (vec u : R)

attribute [instance] Weight.fintype Weight.decidableEqIndex

namespace Weight
variable {N : ℕ} (𝒱 : Weight N) {R S K : Type} [CommRing R] [CommRing K]

def one : Weight 1 where
  wt _ := 0
  anti := Subsingleton.strictAnti _
  low := 0
  isLeast := by simp
  d := Unit
  poly := 1
  poly_one R _ := by simp
  poly_mul R _ g h := by simp
  indep := by simp [Fintype.linearIndependent_iff, Fintype.sum_prod_type]
  hw _ := 0
  highestWeightEq := by simp
  homog _ _ := by simp [MvPolynomial.isHomogeneous_one]
  vec := 1
  vec_ne := one_ne_zero
  poly_vec R _ g _ := by simp

def shift : ℤ := 𝒱.low + N - 1

def ρ : Matrix (Fin N) (Fin N) R →* Matrix 𝒱.d 𝒱.d R where
  toFun g := 𝒱.poly.map (evalMat g)
  map_one' := 𝒱.poly_one R
  map_mul' := 𝒱.poly_mul R

def rep : GL (Fin N) R →* Matrix 𝒱.d 𝒱.d R where
  toFun g := ((g.det ^ 𝒱.shift : Rˣ) : R) • 𝒱.ρ (g : Matrix (Fin N) (Fin N) R)
  map_one' := by simp
  map_mul' g h := by rw [smul_mul_smul_comm, map_mul, mul_zpow, Units.val_mul, Units.val_mul, map_mul]

variable [Fintype S] [DecidableEq S]

def tens : (S → Matrix 𝒱.d 𝒱.d R) →* Matrix (S → 𝒱.d) (S → 𝒱.d) R where
  toFun A := .of fun u v => ∏ σ, A σ (u σ) (v σ)
  map_one' := by ext u v; simp [Matrix.one_apply, Finset.prod_boole, funext_iff]
  map_mul' A B := by ext u v; simp [Matrix.mul_apply, Finset.prod_univ_sum, Finset.prod_mul_distrib]

def twist (e : S → K →+* R) (χ : Kˣ →* Rˣ) : GL (Fin N) K →* Matrix (S → 𝒱.d) (S → 𝒱.d) R where
  toFun g := (χ g.det : R) • 𝒱.tens fun σ => 𝒱.rep (g.map (e σ))
  map_one' := by simp [← Pi.one_def]
  map_mul' g h := by rw [smul_mul_smul_comm, ← map_mul]; simp only [map_mul, Units.val_mul, Pi.mul_def]

def fact (k : ℤ) : ℕ := ∏ i, (𝒱.wt i + k - 1).toNat !

def doubledWeightSize (k : ℤ) : ℤ := ∑ i, (2 * (𝒱.wt i + k) - 1)

end Weight
end ArtinSoluble.L.Loc
