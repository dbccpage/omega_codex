import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
noncomputable section
open scoped Classical
namespace ArtinAllFields.GaloisLifts.LiftPatterns
open Gal Polynomial
variable {n : ℕ} {J R R' O Λ : Type}

abbrev Pattern (J : Type) (n : ℕ) : Type := J → Setoid (Fin (n + 1))

namespace Pattern
variable (π : Pattern J n)

def Collides (w : J) (i : Fin (n + 1)) : Prop := ∃ k < i, π w k i

def SparseAt (i : Fin (n + 1)) : Prop := {w | π.Collides w i}.Subsingleton

def trunc {m : ℕ} (l : m ≤ n) : Pattern J m := fun w => (π w).comap (Fin.castLE (Nat.succ_le_succ l))

end Pattern

def block [CommRing R] (t : Fin n → R) (j : Fin (n + 1)) (y : Mat n R) : Mat j R := (toMat t y).submatrix (Fin.castLE j.2) (Fin.castLE j.2)

@[ext] structure Loc (J : Type) (n : ℕ) (R : Type) where
  t : Fin n → R
  g : J → Mat n R
  u : J → Fin (n + 1) → R
  h : J → Fin (n + 1) → R

namespace Loc
variable (x : Loc J n R) (π : Pattern J n) (j : Fin (n + 1))

@[simps] def map (f : R → R') : Loc J n R' := ⟨f ∘ x.t, fun w => (x.g w).map f, fun w => f ∘ x.u w, fun w => f ∘ x.h w⟩

variable [CommRing R]

def poly (w : J) : R[X] := ∑ i, C (x.h w i) * (X - 1) ^ i.1

def τ (w : J) : Mat n R := 1 + orderPolyShift x.t (x.h w) (x.g w)

structure IsBlockThenCharacters : Prop where
  t_zero : ∀ i : Fin n, j.1 ≤ i.1 → x.t i = 0
  charpoly : ∀ w, (toMat x.t (x.g w)).charpoly = ∏ i, (X - C (x.u w i))
  diag : ∀ w, ∀ i > j, x.g w i i = x.u w i

structure In : Prop extends x.IsBlockThenCharacters j where
  same : ∀ w i k, π w i k → x.u w i = x.u w k
  dvd : ∀ w, (∏ i with ¬ π.Collides w i, (X - C (x.u w i))) ∣ x.poly w

def Cyc (w : J) (i : Fin (n + 1)) : Prop :=
  ∀ v : Fin (n + 1) → R, (∃ η, ∀ k ≤ i, orderPolyShift x.t η (x.g w) k i = v k) ∧ ∃ η, ∀ k ≤ i, orderPolyShift x.t η (x.g w) i k = v k

structure IsReg : Prop extends x.In π j where
  t_ne : ∀ i : Fin n, i.1 < j.1 → x.t i ≠ 0
  diff : ∀ w i k, x.u w i = x.u w k → π w i k
  cyc : ∀ w i, x.Cyc w i

def Sloped : Prop := ∀ w i k, i ≠ k → x.u w i = x.u w k → (derivative (x.poly w)).eval (x.u w i) ≠ 0

structure IsSt : Prop extends x.IsReg π j where
  sloped : x.Sloped

def Moves : Prop := ∀ v : J → Fin (j.1 + 1) → R, ∃ z : Loc J n (DualNumber R), z.map TrivSqZeroExt.fst = x ∧
  ∀ w i, ((block z.t j (z.g w)).charpoly.coeff (Fin.val i)).snd = v w i

def trunc {m : ℕ} (l : m ≤ n) : Loc J m R :=
  let e := Fin.castLE (Nat.succ_le_succ l)
  ⟨x.t ∘ Fin.castLE l, fun w => (x.g w).submatrix e e, fun w => x.u w ∘ e, fun w i => (taylor 1 (x.poly w %ₘ ∏ k, (X - C (x.u w (e k))))).coeff i⟩

end Loc

variable [CommRing R] [CommRing O] [CommRing Λ] [Algebra O Λ] (p : ℕ)

structure Base (J : Type) (n : ℕ) (Λ : Type) [CommRing Λ] where
  t : Fin n → Λ
  g : J → Mat n Λ
  τ : J → Mat n Λ
  ord : J → ℕ
  ty : Ideal Λ

variable (J n Λ) in
abbrev AmbientPatternRing : Type := MvPolynomial (J × Fin (n + 1) ⊕ J × Fin (n + 1)) Λ

def point (f : Λ →+* R) (x : Loc J n R) : AmbientPatternRing n J Λ →+* R := MvPolynomial.eval₂Hom f (Sum.elim (fun a => x.u a.1 a.2) fun a => x.h a.1 a.2)

namespace Base
variable (B : Base J n Λ) (π : Pattern J n) (ω : J → Fin (n + 1) → O) (j : Fin (n + 1)) (y : AmbientPatternRing n J Λ →+* R)

variable (J n) in
abbrev PatternCoordinate : Type := Fin n ⊕ J × Fin (n + 1) × Fin (n + 1) ⊕ J × Fin (n + 1) × Fin (n + 1)

def patternCoordinates (t : Fin n → R) (g τ : J → Mat n R) : PatternCoordinate n J → R := Sum.elim t (Sum.elim (fun a => (g a.1 - 1) a.2.1 a.2.2) fun a => (τ a.1 - 1) a.2.1 a.2.2)

variable (O) in
structure IsFree : Prop where
  ord : ∀ w, n < B.ord w ∧ ∃ a, B.ord w = p ^ a
  pres : ∃ (z : ℕ) (φ : MvPowerSeries (PatternCoordinate n J ⊕ Fin z) O →ₐ[O] Λ ⧸ B.ty), Function.Surjective φ ∧
    (∀ c, φ (.X (.inl c)) = Ideal.Quotient.mk _ (patternCoordinates B.t B.g B.τ c)) ∧
    ∀ (R : Type) [CommRing R] (f : MvPowerSeries (PatternCoordinate n J ⊕ Fin z) O →+* R) (x : Loc J n R), (∀ c, f (.X (.inl c)) = patternCoordinates x.t x.g x.τ c) →
      (∀ w, opow x.t (x.τ w) (B.ord w) = 1) → ∀ a, φ a = 0 → f a = 0

def IsType : Prop := ∀ w, Function.Injective (ω w) ∧ ∀ i, ω w i ^ B.ord w = 1

@[simps] def loc : Loc J n R :=
  ⟨fun i => y (.C (B.t i)), fun w => (B.g w).map fun a => y (.C a), fun w i => y (.X (.inl (w, i))), fun w i => y (.X (.inr (w, i)))⟩

structure IsPt : Prop where
  ty : ∀ a ∈ B.ty, y (.C a) = 0
  τ : ∀ w, (B.τ w).map (fun a => y (.C a)) = (B.loc y).τ w

structure IsPatternLocusPoint (fl : Bool) (y : AmbientPatternRing n J Λ →+* R) : Prop extends B.IsPt y where
  char : (p : R) = 0
  mem : (B.loc y).In π j
  flat : fl → (B.loc y).h = 0

def zIdeal (fl : Bool) : Ideal (AmbientPatternRing n J Λ) := sInf {P | P.IsPrime ∧ B.IsPatternLocusPoint p π j fl (Ideal.Quotient.mk P)}

structure OnY : Prop extends B.IsPt y where
  on : (B.loc y).IsBlockThenCharacters j
  type : ∀ w i, 1 + ((B.loc y).poly w).eval ((B.loc y).u w i) = y (algebraMap O _ (ω w i))

def eqs : Ideal (AmbientPatternRing n J Λ) := sInf {I | B.OnY ω j (Ideal.Quotient.mk I)}

def yIdeal : Ideal (AmbientPatternRing n J Λ) := .span {a | ∃ s ∉ B.zIdeal p ⊥ j true, s * a ∈ B.eqs ω j}

abbrev Y : Type := AmbientPatternRing n J Λ ⧸ B.yIdeal p ω j

end Base

variable (O) in
class IsCoef [IsDomain O] [IsDiscreteValuationRing O] : Prop where
  ne : (p : O) ≠ 0
  mem : (p : O) ∈ IsLocalRing.maximalIdeal O

end ArtinAllFields.GaloisLifts.LiftPatterns
