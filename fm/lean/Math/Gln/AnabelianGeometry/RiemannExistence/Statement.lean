import Mathlib

noncomputable section

namespace NonPolarizableAndCovers

def Pts (A : Type) [CommRing A] [Algebra ℂ A] : Type := A →ₐ[ℂ] ℂ

instance instTopPts (A : Type) [CommRing A] [Algebra ℂ A] : TopologicalSpace (Pts A) :=
  TopologicalSpace.induced (fun (φ : A →ₐ[ℂ] ℂ) (a : A) => φ a) inferInstance

def Pts.hom {A : Type} [CommRing A] [Algebra ℂ A] (φ : Pts A) : A →ₐ[ℂ] ℂ := φ

def Pts.res {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [Algebra A B]
    [IsScalarTower ℂ A B] (φ : Pts B) : Pts A :=
  (φ : B →ₐ[ℂ] ℂ).comp (IsScalarTower.toAlgHom ℂ A B)

theorem Pts.continuous_eval {A : Type} [CommRing A] [Algebra ℂ A] (a : A) :
    Continuous (fun φ : Pts A => φ.hom a) :=
  (continuous_apply a).comp continuous_induced_dom

theorem Pts.continuous_res {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [Algebra A B] [IsScalarTower ℂ A B] : Continuous (Pts.res : Pts B → Pts A) :=
  continuous_induced_rng.2 (continuous_pi fun a => Pts.continuous_eval (algebraMap A B a))

variable {A : Type} [CommRing A] [Algebra ℂ A] {Y : Type} [TopologicalSpace Y]

def pull (p : C(Y, Pts A)) : A →+* C(Y, ℂ) where
  toFun a := ⟨fun y => (p y).hom a, (Pts.continuous_eval a).comp p.continuous⟩
  map_one' := by ext y; exact map_one (p y).hom
  map_mul' a b := by ext y; exact map_mul (p y).hom a b
  map_zero' := by ext y; exact map_zero (p y).hom
  map_add' a b := by ext y; exact map_add (p y).hom a b

def IntFun (p : C(Y, Pts A)) : Subalgebra ℂ C(Y, ℂ) where
  carrier := {f | (pull p).IsIntegralElem f}
  mul_mem' := fun ha hb => RingHom.IsIntegralElem.mul _ ha hb
  add_mem' := fun ha hb => RingHom.IsIntegralElem.add _ ha hb
  algebraMap_mem' := fun c => by
    have : algebraMap ℂ C(Y, ℂ) c = pull p (algebraMap ℂ A c) := by
      ext y; exact ((p y).hom.commutes c).symm
    rw [this]; exact (pull p).isIntegralElem_map

def toIntFun (p : C(Y, Pts A)) : A →+* IntFun p :=
  (pull p).codRestrict (IntFun p) (fun _ => (pull p).isIntegralElem_map)

def ev (p : C(Y, Pts A)) (y : Y) : Pts (IntFun p) :=
  ((ContinuousMap.evalAlgHom ℂ ℂ y).comp (IntFun p).val : IntFun p →ₐ[ℂ] ℂ)

def RiemannExistenceAffine : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
    (Y : Type) [TopologicalSpace Y] (p : C(Y, Pts A)),
    IsCoveringMap p → (∀ x, Finite (p ⁻¹' {x})) →
    (toIntFun p).Etale ∧ (toIntFun p).Finite ∧ IsHomeomorph (ev p)

def RiemannExistenceConverse : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (B : Type) [CommRing B] [Algebra A B] [Algebra ℂ B] [IsScalarTower ℂ A B],
    Algebra.Etale A B → Module.Finite A B →
    IsCoveringMap (Pts.res : Pts B → Pts A) ∧ ∀ x : Pts A, Finite ((Pts.res : Pts B → Pts A) ⁻¹' {x})

def RiemannExistenceInverse : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
    (B : Type) [CommRing B] [Algebra A B] [Algebra ℂ B] [IsScalarTower ℂ A B],
    Algebra.Etale A B → Module.Finite A B →
    Function.Injective (pull (ContinuousMap.id (Pts B))) ∧
      ∀ f : C(Pts B, ℂ), f ∈ IntFun (⟨(Pts.res : Pts B → Pts A), Pts.continuous_res⟩ : C(Pts B, Pts A)) ↔
        ∃ b : B, pull (ContinuousMap.id (Pts B)) b = f

def RiemannExistenceTheorem : Prop := RiemannExistenceAffine ∧ RiemannExistenceConverse ∧ RiemannExistenceInverse

end NonPolarizableAndCovers

end
