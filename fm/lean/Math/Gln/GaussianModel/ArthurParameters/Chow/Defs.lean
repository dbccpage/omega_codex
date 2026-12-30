import Gln.GaussianModel.Ramanujan.Cycles.FrobeniusGrading.Grading
import Gln.GaussianModel.Ramanujan.Cycles.Degree.Points
import Gln.GaussianModel.Ramanujan.Cycles.Product.Subvarieties

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Chow
open RamanujanBound Variety
variable {k : Type} [Field k] {X Y : Variety k}

abbrev Cycle (X : Variety k) := X.Point →₀ ℂ

def div (x : X.Point) (s : X.Form) : Cycle X := ∑ᶠ (y) (_ : x ⋖ y), .single y (x.order y s.val)

abbrev on (S : Set X.Point) : Submodule ℂ (Cycle X) := Finsupp.supported ℂ ℂ S

def rat (S : Set X.Point) : Submodule ℂ (Cycle X) :=
  .span ℂ {z | ∃ x ∈ S, ∃ s t : X.Form, s.deg = t.deg ∧ s.val ∉ x.ideal ∧ t.val ∉ x.ideal ∧ z = div x s - div x t}

theorem rat_mono : Monotone (rat (X := X)) := fun _ _ l => Submodule.span_mono fun _ ⟨x, m, h⟩ => ⟨x, l m, h⟩

structure IsMap (S : Set Y.Point) (f : Y.Point → X.Point) : Prop where
  upper : IsUpperSet S
  graph : ∀ y ∈ S, ∃ z, (Y.fst X).pt z = y ∧ ∀ w ≥ z, (Y.snd X).pt w = f ((Y.fst X).pt w)

structure IsSection (S : Set X.Point) (g : X.G) (a : X.Coords k → k) : Prop where
  homog {v w : X.Coords k} (χ : AddChar X.G k) : v.pt ∈ S → (∀ g, ∀ b ∈ X.deg g, w.eval b = χ g * v.eval b) → a w = χ g * a v
  regular (R : Type) [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] (u : X.A →ₐ[k] R) : X.irr.map u = ⊤ →
    (∃ x ∈ S, ∀ b ∈ x.ideal, u b = 0) → ∃ r : R, ∀ (φ : R →ₐ[k] k) (v : X.Coords k), v.eval = φ.comp u → a v = φ r

structure IsLift (S : Set Y.Point) (f : Y.Point → X.Point) (e : X.G →+ Y.G) (Φ : Y.Coords k → X.Coords k) : Prop extends IsMap S f where
  pt (v : Y.Coords k) : v.pt ∈ S → f v.pt = (Φ v).pt
  forms (s : X.Form) : IsSection S (e s.deg) fun v => (Φ v).eval s.val

structure Divisor (X : Variety k) where
  dom : Set X.Point
  upper : IsUpperSet dom
  deg : X.G
  val : X.Coords k → k
  isSection : IsSection dom deg val

def Divisor.zeros (D : Divisor X) : Set X.Point := {x ∈ D.dom | ∀ v : X.Coords k, x ≤ v.pt → D.val v = 0}

@[simps] def Divisor.zero (g : X.G) : Divisor X := ⟨.univ, isUpperSet_univ, g, 0, by simp, fun _ _ _ _ _ _ _ _ => ⟨0, by simp⟩⟩

variable {G G' G'' A : Type} [AddCommGroup G] [AddCommGroup G'] [AddCommGroup G''] [CommRing A] [Algebra ℂ A]

variable (G) in
def Sym : Type := SymmetricAlgebra ℂ (TensorProduct ℤ ℂ G)
deriving CommRing, Algebra ℂ

def c₁ : G →+ Sym G := (SymmetricAlgebra.ι ℂ (TensorProduct ℤ ℂ G)).toAddMonoidHom.comp (TensorProduct.mk ℤ ℂ G 1).toAddMonoidHom

namespace Sym

def lift (e : G →+ A) : Sym G →ₐ[ℂ] A := SymmetricAlgebra.lift (e.toIntLinearMap.liftBaseChange ℂ)

@[simp] theorem lift_c₁ (e : G →+ A) (g) : lift e (c₁ g) = e g := (SymmetricAlgebra.lift_ι_apply ..).trans (by simp)

@[elab_as_elim] theorem induction {p : Sym G → Prop} (P : Sym G) (one : p 1) (add : ∀ P Q, p P → p Q → p (P + Q))
    (smul : ∀ (a : ℂ) P, p P → p (a • P)) (mul : ∀ g P, p P → p (c₁ g * P)) : p P := by
  suffices ∀ Q, p Q → p (P * Q) by simpa using this 1 one
  refine SymmetricAlgebra.induction (R := ℂ) (M := TensorProduct ℤ ℂ G) (motive := fun P : Sym G => ∀ Q, p Q → p (P * Q)) (fun a Q h => ?_) (fun x Q h => ?_)
    (fun (P P' : Sym G) a b Q h => mul_assoc P P' Q ▸ a _ (b Q h)) (fun (P P' : Sym G) a b Q h => add_mul P P' Q ▸ add _ _ (a Q h) (b Q h)) P
  · exact cast (congrArg p (Algebra.smul_def a Q)) (smul a Q h)
  let i : TensorProduct ℤ ℂ G →ₗ[ℂ] Sym G := SymmetricAlgebra.ι ℂ _
  change p (i x * Q)
  induction x with
  | add x y a b => simpa [add_mul] using add _ _ a b
  | tmul a g => rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, smul_mul_assoc]; exact smul a _ (mul g Q h)

theorem ext {φ ψ : Sym G →ₐ[ℂ] A} (h : ∀ g, φ (c₁ g) = ψ (c₁ g)) (P) : φ P = ψ P := by induction P using induction <;> simp [*]

def map (e : G →+ G') : Sym G →ₐ[ℂ] Sym G' := lift (c₁.comp e)

@[simp] theorem map_c₁ (e : G →+ G') (g) : map e (c₁ g) = c₁ (e g) := lift_c₁ ..
theorem lift_map (l : G' →+ A) (e : G →+ G') (P) : lift l (map e P) = lift (l.comp e) P := ext (φ := (lift l).comp (map e)) (by simp) P
theorem map_map (l : G' →+ G'') (e : G →+ G') (P) : map l (map e P) = map (l.comp e) P := lift_map ..
@[simp] theorem map_id (P : Sym G) : map (.id G) P = P := ext (ψ := .id ℂ _) (by simp) P

end Sym
end ArthurParameters.Chow
