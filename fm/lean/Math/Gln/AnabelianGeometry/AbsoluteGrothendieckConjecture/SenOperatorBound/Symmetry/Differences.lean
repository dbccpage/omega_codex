import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.MagnusExpansion.Differences

namespace AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors
open AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section

section
variable {F : Type} [Group F] {A : Type} [AddCommGroup A]

def iteratedDifference : List F → (F → A) → (F → A)
  | [], h => h
  | v :: l, h => iteratedDifference l (fun y => h (v * y) - h y)

theorem dif_append_eq_dif_iteratedDifference : ∀ (l1 l2 : List F) (h : F → A), dif (l1 ++ l2) h = dif l2 (iteratedDifference l1 h)
  | [], l2, h => rfl
  | v :: l1, l2, h => by
    simp only [List.cons_append, dif, iteratedDifference]
    exact dif_append_eq_dif_iteratedDifference l1 l2 _

theorem dif_eq_iteratedDifference_one (l : List F) (h : F → A) : dif l h = iteratedDifference l h 1 := by
  have e := dif_append_eq_dif_iteratedDifference l [] h
  rw [List.append_nil] at e
  rw [e]; rfl

theorem iteratedDifference_mul_right : ∀ (l : List F) (h : F → A) (z x : F),
    iteratedDifference l (fun y => h (y * z)) x = iteratedDifference l h (x * z)
  | [], h, z, x => rfl
  | v :: l, h, z, x => by
    simp only [iteratedDifference]
    rw [← iteratedDifference_mul_right l]
    have e : (fun y => h (v * y * z) - h (y * z)) = (fun y => (fun y => h (v * y) - h y) (y * z)) := by
      funext y; simp only [mul_assoc]
    rw [e]

theorem iteratedDifference_sub₃ : ∀ (l : List F) (h h' : F → A) (x : F),
    iteratedDifference l (fun y => h y - h' y) x = iteratedDifference l h x - iteratedDifference l h' x
  | [], h, h', x => rfl
  | v :: l, h, h', x => by
    simp only [iteratedDifference]
    rw [← iteratedDifference_sub₃ l]
    have e : (fun y => h (v * y) - h' (v * y) - (h y - h' y)) =
        (fun y => (h (v * y) - h y) - (h' (v * y) - h' y)) := by
      funext y; abel
    rw [e]

theorem jet_hi (f : F → A)
    (hj : ∀ l : List F, l.length = 3 → ∀ y, dif l (fun z => f (z * y) - f z) = 0) :
    ∀ l : List F, 3 < l.length → dif l f = 0 := by
  intro l hl
  have hsplit := (List.take_append_drop 3 l).symm
  obtain ⟨y, m, hm⟩ : ∃ y m, l.drop 3 = y :: m := by
    cases h : l.drop 3 with
    | nil => rw [List.drop_eq_nil_iff] at h; omega
    | cons y m => exact ⟨y, m, rfl⟩
  rw [hsplit, hm, dif_append_eq_dif_iteratedDifference]
  set E := iteratedDifference (l.take 3) f
  have hE : ∀ x, E x = E 1 := by
    intro x
    have h3 := hj (l.take 3) (by simp; omega) x
    rw [dif_eq_iteratedDifference_one, iteratedDifference_sub₃, iteratedDifference_mul_right, one_mul] at h3
    exact sub_eq_zero.1 h3
  simp only [dif]
  have e : (fun z => E (y * z) - E z) = fun _ => (0 : A) := by
    funext z; rw [hE (y * z), hE z, sub_self]
  rw [e]
  exact AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.dif_fun_zero m

end

theorem dif_quadratic_hom_eq_zero_of_length_three {F : Type} [Group F] {K : Type} [CommRing K] (α β : F → K)
    (hα : ∀ x y, α (x * y) = α x + α y) (hβ : ∀ x y, β (x * y) = β x + β y) (c0 c1 c2 c3 : K) :
    ∀ l : List F, l.length = 3 →
      dif l (fun x => c0 + c1 * α x + c2 * β x + c3 * (α x * β x)) = 0 := by
  have hα1 : α 1 = 0 := by have := hα 1 1; simp at this; exact this
  have hβ1 : β 1 = 0 := by have := hβ 1 1; simp at this; exact this
  intro l hl
  match l, hl with
  | [v1, v2, v3], _ =>
    simp only [dif, hα, hβ, mul_one, hα1, hβ1]
    ring

end
end AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors
