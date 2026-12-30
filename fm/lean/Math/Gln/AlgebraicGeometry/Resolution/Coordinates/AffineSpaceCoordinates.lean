import Mathlib

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

abbrev affineSpaceIdx (k : Type u) [Field k] (n : Type u) : Scheme.{u} :=
  AlgebraicGeometry.AffineSpace n (Spec (CommRingCat.of k))

abbrev affineSpaceIdxStruct (k : Type u) [Field k] (n : Type u) :
    affineSpaceIdx k n ⟶ Spec (CommRingCat.of k) :=
  affineSpaceIdx k n ↘ Spec (CommRingCat.of k)

def coordPullback {k : Type u} [Field k] {Y : Scheme.{u}} {n : Type u}
    (f : Y ⟶ affineSpaceIdx k n) (i : n) : Γ(Y, ⊤) :=
  f.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i)

@[simp]
theorem coordPullback_def {k : Type u} [Field k] {Y : Scheme.{u}} {n : Type u}
    (f : Y ⟶ affineSpaceIdx k n) (i : n) :
    coordPullback f i = f.appTop (AffineSpace.coord (Spec (CommRingCat.of k)) i) := rfl

def coordVectorLeft {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affineSpaceIdx k (ULift.{u} (Fin n))) :
    ULift.{u} (Fin n ⊕ Fin m) → Γ(Y, ⊤) :=
  fun i => Sum.elim (fun a => coordPullback f (ULift.up a)) (fun _ => 0) i.down

@[simp]
theorem coordVectorLeft_inl {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affineSpaceIdx k (ULift.{u} (Fin n))) (a : Fin n) :
    coordVectorLeft n m f (ULift.up (Sum.inl a)) = coordPullback f (ULift.up a) := rfl

@[simp]
theorem coordVectorLeft_inr {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affineSpaceIdx k (ULift.{u} (Fin n))) (b : Fin m) :
    coordVectorLeft n m f (ULift.up (Sum.inr b)) = 0 := rfl

def coordVectorRight {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affineSpaceIdx k (ULift.{u} (Fin m))) :
    ULift.{u} (Fin n ⊕ Fin m) → Γ(Y, ⊤) :=
  fun i => Sum.elim (fun _ => 0) (fun b => coordPullback f (ULift.up b)) i.down

@[simp]
theorem coordVectorRight_inl {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affineSpaceIdx k (ULift.{u} (Fin m))) (a : Fin n) :
    coordVectorRight n m f (ULift.up (Sum.inl a)) = 0 := rfl

@[simp]
theorem coordVectorRight_inr {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (f : Y ⟶ affineSpaceIdx k (ULift.{u} (Fin m))) (b : Fin m) :
    coordVectorRight n m f (ULift.up (Sum.inr b)) = coordPullback f (ULift.up b) := rfl

end Hironaka
