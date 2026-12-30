import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Chebotarev
noncomputable section
namespace ArtinSoluble.D
open Lines Polynomial
variable {p : ℕ} [Fact p.Prime] (K : LimitField p) (T : Set (Place p)) {B : Type} [CommRing B] [Algebra (PadicAlgCl p) B]

def Homs : Submodule ℤ_[p] (K.toSubgroup → ℤ_[p]) where
  carrier := {l | (∀ a b, l (a * b) = l a + l b) ∧ Continuous l ∧ ∀ w ∉ T, ∀ g : K.toSubgroup, ↑g ∈ w.I → l g = 0}
  zero_mem' := ⟨by simp, continuous_const, by simp⟩
  add_mem' a b := ⟨fun x y => by simp only [Pi.add_apply, a.1, b.1]; ring, a.2.1.add b.2.1,
    fun w hw g hg => by simp [a.2.2 w hw g hg, b.2.2 w hw g hg]⟩
  smul_mem' r _ a := ⟨fun x y => by simp [a.1, mul_add], a.2.1.const_smul r, fun w hw g hg => by simp [a.2.2 w hw g hg]⟩

def Tame : Submodule ℤ_[p] (K.toSubgroup → ℤ_[p]) where
  carrier := {l | l ∈ Homs K T ∧ ∀ w ∈ pPlaces p, ∀ g : K.toSubgroup, ↑g ∈ w.D → l g = 0}
  zero_mem' := by simp
  add_mem' a b := ⟨add_mem a.1 b.1, fun w hw g hg => by simp [a.2 w hw g hg, b.2 w hw g hg]⟩
  smul_mem' r _ a := ⟨Submodule.smul_mem _ r a.1, fun w hw g hg => by simp [a.2 w hw g hg]⟩

def zq : ℤ_[p] →+* PadicAlgCl p := (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom

def up {G : Type} : (G → ℤ_[p]) →+* G → PadicAlgCl p := zq.compLeft G

@[simp] theorem up_apply {G : Type} (l : G → ℤ_[p]) (g : G) : up l g = zq (l g) := rfl

def Fn {G : Type} (M : Submodule ℤ_[p] (G → ℤ_[p])) : Subalgebra (PadicAlgCl p) (G → PadicAlgCl p) :=
  Algebra.adjoin _ (up '' (M : Set (G → ℤ_[p])))

def lev (J : Finset (Marked p)) : Set (Place p) := T ∪ ⋃ q ∈ J, q.w.prime K

structure New (J : Finset (Marked p)) : Prop where
  std : ∀ q ∈ J, IsStd K q
  not_mem : ∀ q ∈ J, q.w ∉ T
  distinct : Distinct K J

structure IsDual (J : Finset (Marked p)) (x : Marked p → K.toSubgroup → ℤ_[p]) : Prop where
  tame : ∀ w ∈ J, x w ∈ Tame K (T ∪ w.w.prime K)
  τ : ∀ w ∈ J, x w (inK _ w.τ) = 1
  φ : ∀ w ∈ J, ∀ z ∈ J, x w (inK _ z.φ) = 0

structure HasChart (J : Finset (Marked p)) : Prop where
  x : ∃ x, IsDual K T J x
  y : ∀ w ∈ J, ∃ y ∈ Tame K T, y (inK _ w.φ) = 1 ∧ ∀ z ∈ J, z ≠ w → y (inK _ z.φ) = 0

def dualFn (J : Finset (Marked p)) : K.toSubgroup → ℤ_[p] := ∏ w ∈ J, Classical.epsilon (IsDual K T J) w

def prodPrimes {M : Type} [CommMonoid M] (f : Place p → M) (Z : Set (Place p)) : M :=
  ∏ᶠ (v : MulAction.orbitRel.Quotient K.toSubgroup (Place p)) (_ : v.out ∈ Z), f v.out

variable (B) in
structure Sys where
  m : Set (Place p) → (K.toSubgroup → PadicAlgCl p) →ₗ[PadicAlgCl p] B
  H : Place p → B[X]

namespace Sys
variable {K} (θ : Sys K B) (S T : Set (Place p))

@[simps] def map {B' : Type} [CommRing B'] [Algebra (PadicAlgCl p) B'] (f : B →ₐ[PadicAlgCl p] B') : Sys K B' :=
  ⟨fun T => f.toLinearMap ∘ₗ θ.m T, fun w => (θ.H w).map f⟩

structure NormRel : Prop where
  level : IsLevel K S
  H_smul : ∀ w ∉ S, ∀ g ∈ K, θ.H (g • w) = θ.H w
  norm : ∀ T, IsLevel K T → S ⊆ T → ∀ w ∉ T, ∀ φ : K.toSubgroup, w.IsFrob K φ → ∀ F ∈ Fn (Tame K T),
    θ.m (T ∪ w.prime K) F = (θ.H w).sum fun n a => a * θ.m T fun g => F (φ ^ n * g)

def arc (l : K.toSubgroup → ℤ_[p]) : PowerSeries B := .mk fun n => θ.m T (up fun g => Ring.choose (l g) n)

def eul (Z : Set (Place p)) : B := prodPrimes K (fun w => (θ.H w).eval 1) Z

def cof (q : Marked p) : B := -(θ.H q.w).derivative.eval 1

def raw (J : Finset (Marked p)) : B := θ.m (lev K T J) (up (dualFn K T J))

end Sys
end ArtinSoluble.D
