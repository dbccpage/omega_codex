import Mathlib

namespace PadicSections
namespace U

def LemD.Rel (R : Type) [CommRing R] (X : Type) (N : ℕ) :
    FreeAlgebra R X → FreeAlgebra R X → Prop :=
  fun a b => ∃ l : List X, N ≤ l.length ∧ a = (l.map (FreeAlgebra.ι R)).prod ∧ b = 0

abbrev LemD.Trunc (R : Type) [CommRing R] (X : Type) (N : ℕ) : Type :=
  RingQuot (LemD.Rel R X N)

noncomputable def LemD.gen (R : Type) [CommRing R] {X : Type} (N : ℕ) (x : X) :
    LemD.Trunc R X N :=
  RingQuot.mkAlgHom R (LemD.Rel R X N) (FreeAlgebra.ι R x)

theorem LemD.isUnit_one_add_gen (R : Type) [CommRing R] {X : Type} (N : ℕ) (x : X) :
    IsUnit (1 + LemD.gen R N x) := by
  refine IsNilpotent.isUnit_one_add ⟨N, ?_⟩
  unfold LemD.gen
  rw [← map_pow, ← map_zero (RingQuot.mkAlgHom R (LemD.Rel R X N))]
  apply RingQuot.mkAlgHom_rel
  refine ⟨List.replicate N x, by simp, ?_, rfl⟩
  simp [List.map_replicate, List.prod_replicate]

noncomputable def LemD.magnusAuxiliaryRingMap (R : Type) [CommRing R] (X : Type) (N : ℕ) :
    FreeGroup X →* (LemD.Trunc R X N)ˣ :=
  FreeGroup.lift fun x => (LemD.isUnit_one_add_gen R N x).unit

def LemD.InD (R : Type) [CommRing R] {X : Type} (n : ℕ) (w : FreeGroup X) : Prop :=
  ((LemD.magnusAuxiliaryRingMap R X n w : (LemD.Trunc R X n)ˣ) : LemD.Trunc R X n) = 1

def LemD.kill {X : Type} [DecidableEq X] (x₁ : X) : FreeGroup X →* FreeGroup X :=
  FreeGroup.lift fun x => if x = x₁ then 1 else FreeGroup.of x

def LemD.ab (p : ℕ) {X : Type} [DecidableEq X] : FreeGroup X →* Multiplicative (X → ZMod p) :=
  FreeGroup.lift fun x => Multiplicative.ofAdd (Pi.single x 1)

abbrev LemD.Y (p : ℕ) {X : Type} (x₁ : X) : Type := Option ({i : X // i ≠ x₁} × Fin p)

def LemD.basis (p : ℕ) {X : Type} (x₁ : X) : LemD.Y p x₁ → FreeGroup X
  | none => FreeGroup.of x₁ ^ p
  | some (i, a) => FreeGroup.of x₁ ^ (a : ℕ) * FreeGroup.of i.1 * (FreeGroup.of x₁ ^ (a : ℕ))⁻¹

def LemD.psi (p : ℕ) {X : Type} (x₁ : X) : FreeGroup (LemD.Y p x₁) →* FreeGroup X :=
  FreeGroup.lift (LemD.basis p x₁)

def LemD.H (p : ℕ) {X : Type} [DecidableEq X] (x₁ : X) : Subgroup (FreeGroup X) where
  carrier := {g | Multiplicative.toAdd (LemD.ab p g) x₁ = 0}
  mul_mem' := by intro a b ha hb; simp_all
  one_mem' := by simp
  inv_mem' := by intro a ha; simp_all

def LemD.Free : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Type) [DecidableEq X] (x₁ : X),
    Function.Injective (LemD.psi p x₁) ∧ (LemD.psi p x₁).range = LemD.H p x₁

def LemD.Stmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Type) [Fintype X] [DecidableEq X] (x₁ : X) (w : FreeGroup X)
    (n : ℕ), w ≠ 1 → LemD.ab p w = 1 → LemD.InD (ZMod p) n w → ¬ LemD.InD (ZMod p) (n + 1) w →
    (LemD.magnusAuxiliaryRingMap (ZMod p) X (n + 1) w : LemD.Trunc (ZMod p) X (n + 1)) ≠
      LemD.magnusAuxiliaryRingMap (ZMod p) X (n + 1) (LemD.kill x₁ w) →
    w ∈ LemD.H p x₁ ∧ (∃ v, LemD.psi p x₁ v = w) ∧
      ∀ v, LemD.psi p x₁ v = w → ¬ LemD.InD (ZMod p) n v

end U
end PadicSections
