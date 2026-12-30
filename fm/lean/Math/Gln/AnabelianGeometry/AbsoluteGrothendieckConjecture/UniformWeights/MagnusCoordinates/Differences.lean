import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Statement

namespace AbsoluteGrothendieck.UniformWeights.MagnusCoordinates₂
open AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section

variable {F : Type} [Group F]

theorem dif_add_pi {A : Type} [AddCommGroup A] (l : List F) (h g : F → A) :
    dif l (h + g) = dif l h + dif l g := by
  induction l generalizing h g with
  | nil => rfl
  | cons v l ih =>
    simp only [dif]
    rw [← ih]
    congr 1
    funext y
    simp only [Pi.add_apply]
    abel

theorem dif_const_zero {A : Type} [AddCommGroup A] (l : List F) : dif l (fun _ : F => (0 : A)) = 0 := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [dif, sub_self]
    exact ih

theorem dif_addMonoidHom_comp {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (l : List F) (h : F → A) :
    dif l (fun y => φ (h y)) = φ (dif l h) := by
  induction l generalizing h with
  | nil => rfl
  | cons v l ih =>
    simp only [dif]
    rw [← ih]
    congr 1
    funext y
    rw [map_sub]

theorem dif_finset_sum {A ι : Type} [AddCommGroup A] (s : Finset ι) (l : List F) (h : ι → F → A) :
    dif l (fun y => ∑ i ∈ s, h i y) = ∑ i ∈ s, dif l (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dif_const_zero l
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [show (fun y => h a y + ∑ i ∈ s, h i y) = h a + fun y => ∑ i ∈ s, h i y from rfl, dif_add_pi, ih]

theorem dif_list_append {A : Type} [AddCommGroup A] (l1 l2 : List F) (h : F → A) :
    dif (l1 ++ l2) h = dif l2 (fun y => dif l1 (fun z => h (z * y))) := by
  induction l1 generalizing h with
  | nil => simp [dif]
  | cons v l1 ih =>
    simp only [List.cons_append, dif]
    rw [ih]
    congr 1
    funext y
    congr 1
    funext z
    rw [mul_assoc]

theorem dif_eq_zero_of_le_length {A : Type} [AddCommGroup A] (j : ℕ) (h : F → A)
    (hj : ∀ l : List F, l.length = j → ∀ y : F, dif l (fun z => h (z * y)) = 0)
    (l : List F) (hl : j ≤ l.length) : dif l h = 0 := by
  rw [← List.take_append_drop j l, dif_list_append]
  have : (fun y => dif (l.take j) (fun z => h (z * y))) = fun _ => (0 : A) := by
    funext y
    exact hj _ (by simp; omega) y
  rw [this, dif_const_zero]

end
end AbsoluteGrothendieck.UniformWeights.MagnusCoordinates₂
