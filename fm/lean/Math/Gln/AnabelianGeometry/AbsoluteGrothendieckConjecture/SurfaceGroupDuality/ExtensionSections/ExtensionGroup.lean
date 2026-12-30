import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.IntermediateStatements

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.ExtensionSections
open Topology
noncomputable section

structure twistedCocycleData (V R : Type) [Group V] [CommRing R] [TopologicalSpace V] [TopologicalSpace R] where
  ps : V →* Rˣ
  c : V → V → R
  A : AddSubgroup R
  c11 : c 1 1 = 0
  twistedCocycle₂ : ∀ v w x : V, c v w + c (v * w) x = (ps v : R) * c w x + c v (w * x)
  cA : ∀ v w : V, c v w ∈ A
  psA : ∀ (v : V) (a : R), a ∈ A → (ps v : R) * a ∈ A
  hps : Continuous fun v : V => (ps v : R)
  hc : Continuous fun q : V × V => c q.1 q.2

variable {V R : Type} [Group V] [CommRing R] [TopologicalSpace V] [TopologicalSpace R] (D : twistedCocycleData V R)

theorem twistedCocycle_one_left (x : V) : D.c 1 x = 0 := by
  have h := D.twistedCocycle₂ 1 1 x
  rw [one_mul, one_mul, D.c11, map_one, Units.val_one, one_mul] at h
  linear_combination -h

theorem twistedCocycle_one_right (x : V) : D.c x 1 = 0 := by
  have h := D.twistedCocycle₂ x 1 1
  rw [mul_one, mul_one, D.c11, mul_zero, zero_add] at h
  linear_combination h

def twistedCocycleMul (x y : V × R) : V × R := (x.1 * y.1, x.2 + (D.ps x.1 : R) * y.2 + D.c x.1 y.1)
def twistedCocycleInv (x : V × R) : V × R := (x.1⁻¹, -((D.ps x.1⁻¹ : R) * x.2) - D.c x.1⁻¹ x.1)

theorem mulP_mem {x y : V × R} (hx : x.2 ∈ D.A) (hy : y.2 ∈ D.A) : (twistedCocycleMul D x y).2 ∈ D.A :=
  D.A.add_mem (D.A.add_mem hx (D.psA _ _ hy)) (D.cA _ _)

theorem invP_mem {x : V × R} (hx : x.2 ∈ D.A) : (twistedCocycleInv D x).2 ∈ D.A :=
  D.A.sub_mem (D.A.neg_mem (D.psA _ _ hx)) (D.cA _ _)

def twistedExtension : Type := {x : V × R // x.2 ∈ D.A}

instance : Mul (twistedExtension D) := ⟨fun x y => ⟨twistedCocycleMul D x.1 y.1, mulP_mem D x.2 y.2⟩⟩
instance : One (twistedExtension D) := ⟨⟨(1, 0), D.A.zero_mem⟩⟩
instance : Inv (twistedExtension D) := ⟨fun x => ⟨twistedCocycleInv D x.1, invP_mem D x.2⟩⟩

theorem twistedExtension_val_mul (x y : twistedExtension D) : (x * y).1 = twistedCocycleMul D x.1 y.1 := rfl
theorem twistedExtension_val_one : (1 : twistedExtension D).1 = (1, 0) := rfl
theorem twistedExtension_val_inv (x : twistedExtension D) : (x⁻¹).1 = twistedCocycleInv D x.1 := rfl

instance : Group (twistedExtension D) := Group.ofLeftAxioms
  (fun x y z => by
    apply Subtype.ext
    simp only [twistedExtension_val_mul, twistedCocycleMul, map_mul, Units.val_mul, Prod.mk.injEq]
    refine ⟨mul_assoc _ _ _, ?_⟩
    linear_combination D.twistedCocycle₂ x.1.1 y.1.1 z.1.1)
  (fun x => by
    apply Subtype.ext
    simp only [twistedExtension_val_mul, twistedExtension_val_one, twistedCocycleMul, map_one, Units.val_one, twistedCocycle_one_left, one_mul, zero_add,
      add_zero])
  (fun x => by
    apply Subtype.ext
    simp only [twistedExtension_val_mul, twistedExtension_val_inv, twistedExtension_val_one, twistedCocycleMul, twistedCocycleInv, inv_mul_cancel, Prod.mk.injEq,
      true_and]
    ring)

instance : TopologicalSpace (twistedExtension D) := instTopologicalSpaceSubtype

theorem continuous_twistedExtension_val : Continuous fun x : twistedExtension D => (x.1 : V × R) := continuous_subtype_val

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.ExtensionSections
