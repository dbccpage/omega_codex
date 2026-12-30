import Gln.GaussianModel.Cohomology.GenericBundles.CokernelPresentation
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.ProjectiveSpaceAndLines

noncomputable section

namespace GaussianCohomology.Angles

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Hall.Angles.Free

variable (r L : ℕ) (o : ℤ)

def level (t : Fin (L + 1)) : Fin r → ℤ := fun _ => (t : ℕ) + o

abbrev Ends := Ord (fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)) (level r L o)

open Classical in
def rel {A B : Type} [Zero B] (P : A → A → Prop) (y : B) : Matrix A A B := .of fun a b => if P a b then y else 0

theorem rel_congr {A B : Type} [Zero B] {P Q : A → A → Prop} {y z : B} (h : ∀ a b, P a b ↔ Q a b) (e : y = z) : rel P y = rel Q z := by
  rw [funext₂ fun a b => propext (h a b), e]

theorem rel_mul {A B : Type} [Fintype A] [Semiring B] {P Q : A → A → Prop} {y z : B} (h : ∀ a b c, P a b → P a c → b = c) :
    rel P y * rel Q z = rel (fun a c => ∃ b, P a b ∧ Q b c) (y * z) := by
  ext a c
  simp only [Matrix.mul_apply, rel, Matrix.of_apply]
  split_ifs with k
  · obtain ⟨b, p, q⟩ := k
    rw [Fintype.sum_eq_single b fun d n => by simp [mt (h a d b · p) n]]
    simp [p, q]
  · exact Finset.sum_eq_zero fun b _ => by split_ifs <;> simp_all

theorem rel_mem {V G A : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] {ω : V → G} [GradedRing (Deg ω)] [Fintype A] [DecidableEq A]
    {deg : A → G} {P : A → A → Prop} {y g} (m : y ∈ Deg ω g) (h : ∀ a b, P a b → deg b - deg a = g) : rel P y ∈ Ord ω deg := fun a b => by
  rw [rel, Matrix.of_apply]; split_ifs with p
  exacts [h a b p ▸ m, zero_mem _]

def vertex (t : ℕ) : Ends r L o :=
  ⟨rel (fun a b => a.1 = t ∧ b = a) 1, rel_mem (SetLike.one_mem_graded _) fun _ _ h => by simp [h.2]⟩

def arrow (i : Fin (r + 1)) : Ends r L o :=
  ⟨rel (fun a b => b.1 = a.1 + 1) ((lines r).x i), rel_mem ((lines r).mem i) fun _ _ h => by ext; simp [level, h]⟩

abbrev small (R : Type) [Ring R] [Norm R] [Neumann R] := frame (level r L r) (lines r) R

end GaussianCohomology.Angles
