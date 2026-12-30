import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.AbelianVariety.PointHom

namespace Abc.ThetaFunction

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev RealVector (n : Type) : Type := (n → ℝ) × (n → ℝ)

def IsPeriodMatrix (Ω : Matrix n n ℂ) : Prop := Ω.IsSymm ∧ (Ω.map im).PosDef

noncomputable def expPiI (t : ℂ) : ℂ := exp (Real.pi * I * t)

def complexOfReal (a : n → ℝ) : n → ℂ := fun i => a i

noncomputable def periodPoint (Ω : Matrix n n ℂ) (a : RealVector n) : n → ℂ :=
  Ω *ᵥ complexOfReal a.1 + complexOfReal a.2

def realSymplectic (a b : RealVector n) : ℝ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def latticeVector (l : (n → ℤ) × (n → ℤ)) : RealVector n := (fun i => l.1 i, fun i => l.2 i)

def IsRationalVector (a : RealVector n) : Prop :=
  ∃ (m : ℕ) (l : (n → ℤ) × (n → ℤ)), m ≠ 0 ∧ (m : ℝ) • a = latticeVector l

def IsHolomorphicSection (Ω : Matrix n n ℂ) (k : ℝ) (F : RealVector n → ℂ) : Prop :=
  ∃ f : (n → ℂ) → ℂ, Differentiable ℂ f ∧ ∀ a,
    F a = expPiI (k * (complexOfReal a.1 ⬝ᵥ periodPoint Ω a)) * f (periodPoint Ω a)

noncomputable def levelTranslate (k : ℝ) (b : RealVector n) (F : RealVector n →
    ℂ) (a : RealVector n) : ℂ := expPiI (k * realSymplectic b a) * F (a + b)

noncomputable def riemannTheta (Ω : Matrix n n ℂ) (z : n → ℂ) : ℂ :=
  ∑' l : n → ℤ, expPiI ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))

noncomputable def realTheta (Ω : Matrix n n ℂ) (a : RealVector n) : ℂ :=
  expPiI (complexOfReal a.1 ⬝ᵥ periodPoint Ω a) * riemannTheta Ω (periodPoint Ω a)

noncomputable def realCharacteristic {m : ℕ} (b : LevelIndex n m) : RealVector n :=
  (fun i => (b.1 i : ℝ) / m, fun i => (b.2 i : ℝ) / m)

noncomputable def thetaCoordinate (m : ℕ) (Ω : Matrix n n ℂ) (a : RealVector n)
    (b : LevelIndex n m) : ℂ :=
  levelTranslate 1 (realCharacteristic b) (realTheta Ω) ((m : ℝ) • a)

noncomputable def holomorphicCoordinate (m : ℕ) (Ω : Matrix n n ℂ) (z : n →
    ℂ) (b : LevelIndex n m) : ℂ :=
  expPiI (complexOfReal (realCharacteristic b).1 ⬝ᵥ (periodPoint Ω (realCharacteristic b) +
    (2 * m : ℂ) • z)) * riemannTheta Ω ((m : ℂ) • z + periodPoint Ω (realCharacteristic b))

end Abc.ThetaFunction

namespace Abc.ThetaFunction

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

abbrev RatVector (n : Type) : Type := (n → ℚ) × (n → ℚ)

def ratSymplectic (a b : RatVector n) : ℚ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def integralLattice (n : Type) : AddSubgroup (RatVector n) :=
  (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1).prod
    (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1)

def ratCharacteristic {m : ℕ} (b : LevelIndex n m) : RatVector n :=
  (fun i => (b.1 i : ℚ) / m, fun i => (b.2 i : ℚ) / m)

def toRealVector (a : RatVector n) : RealVector n := (fun i => a.1 i, fun i => a.2 i)

structure IsThetaValues (r : ℕ) (e : ℚ → k) (θ : RatVector n → k) : Prop where
  add : ∀ s t, e (s + t) = e s * e t
  one : e 1 = -1
  even : ∀ a, θ (-a) = θ a
  per : ∀ a, ∀ l ∈ integralLattice n, θ (a + l) = e (l.1 ⬝ᵥ l.2 + ratSymplectic a l) * θ a
  riemannTheta₂ : ∃ c : LevelIndex n r → ℚ, ∀ a : Fin (2 * r) → RatVector n,
    r ^ Fintype.card n * ∏ i, θ (a i - (r : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b, e (c b + ratSymplectic (ratCharacteristic b) (∑ j, a j)) * ∏ i,
        θ (a i + ratCharacteristic b)

def HasCoarseSupport (r : ℕ) (θ : RatVector n → k) : Prop :=
  ∀ a, ∃ b, r • b ∈ integralLattice n ∧ θ (a + b) ≠ 0

def ratCoordinate (m : ℕ) (e : ℚ → k) (θ : RatVector n → k) (a : RatVector n) (b : LevelIndex n m) :
    k :=
  e (ratSymplectic (ratCharacteristic b) (m • a)) * θ (m • a + ratCharacteristic b)

end Abc.ThetaFunction

namespace Abc.ThetaFunction

open Matrix CategoryTheory MonObj
section
variable {n : Type} [Fintype n] [DecidableEq n]

def ActsOnValues {k : Type} [Field k] (E : ℚ → k) (θ : RatVector n → k) (g : k → k) (N : ℕ)
    (U : RatVector n →ₗ[ℚ] RatVector n) : Prop :=
  (∀ l ∈ integralLattice n, U l ∈ integralLattice n) ∧ ∀ a, N • a ∈ integralLattice n →
    g (θ a) = θ (U a) ∧
    ∀ b, N • b ∈ integralLattice n → g (E (ratSymplectic a b)) = E (ratSymplectic (U a) (U b))

end

end Abc.ThetaFunction

section
open Abc.AbelianVariety Abc.Galois
namespace Abc.ThetaFunction

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgNumberField} {e : AlgNumbers →+* ℂ} {B : Variety M}
    {w : B.X ⟶ B.X}
  {j : RealVector (Fin g) →+ ValuedPoint B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}

def _root_.Abc.ComplexTorus.matrixAction {k : Type} [CommRing k] (s : Matrix (Fin g) (Fin g) ℤ)
    (a : (Fin g → k) × (Fin g → k)) :
    (Fin g → k) × (Fin g → k) := (s.map (↑) *ᵥ a.1, sᵀ.map (↑) *ᵥ a.2)

end Abc.ThetaFunction

end

namespace Abc.ThetaFunction

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

def IsPrimitiveCharacter (e : ℚ → k) : Prop := ∀ m : ℕ, (m : k) ≠ 0 → IsPrimitiveRoot (e (2 / m)) m

end Abc.ThetaFunction

namespace Abc.ThetaFunction

open Matrix MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {e : ℚ → k}
section

theorem eval_smul_left_of_isWeightedHomogeneous {I : Type} {P : MvPolynomial (I ⊕ I) k} {s t : ℕ}
    (h : IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) P (s, t))
    (c : k) (u v : I → k) : eval (Sum.elim (c • u) v) P = c ^ s * eval (Sum.elim u v) P := by
  have key : ∀ m : I ⊕ I →₀ ℕ, (m.prod fun i n => Sum.elim (c • u) v i ^ n) =
      c ^ (Finsupp.weight (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) m).1 *
        m.prod fun i n => Sum.elim u v i ^ n := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m m' a b =>
      rw [map_add, Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _,
        Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _, a, b, Prod.fst_add, pow_add]
      ring
    | single s n => rcases s with s | s <;> simp [Finsupp.weight_single, mul_pow]
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := key m
  rw [h (mem_support_iff.1 hm)] at this
  exact (congrArg _ this).trans (mul_left_comm _ _ _)

end

end Abc.ThetaFunction
