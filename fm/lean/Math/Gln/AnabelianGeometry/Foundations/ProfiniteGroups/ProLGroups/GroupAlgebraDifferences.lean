import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.TrivialIntersection

noncomputable section

namespace PadicSections
namespace G
namespace GroupAlgebraDifferences

open MonoidAlgebra

variable {l : ℕ} {Q : Type} [Group Q]

def lin (f : Q → ZMod l) : MonoidAlgebra (ZMod l) Q →+ ZMod l :=
  MonoidAlgebra.liftNC (AddMonoidHom.id (ZMod l)) f

def aug : MonoidAlgebra (ZMod l) Q →+ ZMod l := lin (fun _ => 1)

theorem lin_single (f : Q → ZMod l) (q : Q) (r : ZMod l) : lin f (single q r) = r * f q := by
  simp [lin, MonoidAlgebra.liftNC_single]

theorem lin_of (f : Q → ZMod l) (q : Q) : lin f (of (ZMod l) Q q) = f q := by
  rw [of_apply, lin_single, one_mul]

theorem lin_one (f : Q → ZMod l) : lin f 1 = f 1 := by
  rw [one_def, lin_single, one_mul]

theorem single_one_comm (r : ZMod l) (z : MonoidAlgebra (ZMod l) Q) :
    single 1 r * z = z * single 1 r := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | single q s => rw [single_mul_single, single_mul_single, one_mul, mul_one, mul_comm]

theorem lin_single_one_mul (f : Q → ZMod l) (r : ZMod l) (z : MonoidAlgebra (ZMod l) Q) :
    lin f (single 1 r * z) = r * lin f z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, mul_add]
  | single q s => rw [single_mul_single, one_mul, lin_single, lin_single, mul_assoc]

theorem single_eq (q : Q) (r : ZMod l) : single q r = single 1 r * of (ZMod l) Q q := by
  rw [of_apply, single_mul_single, one_mul, mul_one]

theorem aug_single (q : Q) (r : ZMod l) : aug (single q r) = r := by
  rw [aug, lin_single, mul_one]

theorem aug_of_mul (q : Q) (z : MonoidAlgebra (ZMod l) Q) :
    aug (of (ZMod l) Q q * z) = aug z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]
  | single q' s => rw [of_apply, single_mul_single, one_mul, aug_single, aug_single]

theorem aug_single_one_mul (r : ZMod l) (z : MonoidAlgebra (ZMod l) Q) :
    aug (single 1 r * z) = r * aug z := lin_single_one_mul _ _ _

theorem aug_of_sub_one (q : Q) : aug (of (ZMod l) Q q - 1) = 0 := by
  rw [map_sub, aug, lin_of, lin_one, sub_self]

def pr {G : Type} [Group G] (π : G →* Q) (hs : List G) : MonoidAlgebra (ZMod l) Q :=
  (hs.map fun h => of (ZMod l) Q (π h) - 1).prod

theorem differenceProduct_nil {G : Type} [Group G] (π : G →* Q) : pr (l := l) π [] = 1 := by
  simp [pr]

theorem differenceProduct_cons {G : Type} [Group G] (π : G →* Q) (h : G) (hs : List G) :
    pr (l := l) π (h :: hs) = (of (ZMod l) Q (π h) - 1) * pr π hs := by
  simp [pr]

theorem differenceProduct_append {G : Type} [Group G] (π : G →* Q) (hs : List G) (g : G) :
    pr (l := l) π (hs ++ [g]) = pr π hs * (of (ZMod l) Q (π g) - 1) := by
  simp [pr, List.prod_append]

theorem dif_eq {G : Type} [Group G] (f : Q → ZMod l) (π : G →* Q) :
    ∀ (hs : List G) (w : MonoidAlgebra (ZMod l) Q) (y : G),
      IteratedRightDifference (fun y => lin f (of (ZMod l) Q (π y) * w)) hs y =
        lin f (of (ZMod l) Q (π y) * (pr π hs * w))
  | [], w, y => by simp [IteratedRightDifference, differenceProduct_nil]
  | h :: hs, w, y => by
    show IteratedRightDifference (fun y => lin f (of (ZMod l) Q (π y) * w)) hs (y * h) -
      IteratedRightDifference (fun y => lin f (of (ZMod l) Q (π y) * w)) hs y = _
    rw [dif_eq f π hs w (y * h), dif_eq f π hs w y, ← map_sub, differenceProduct_cons]
    congr 1
    simp only [map_mul, sub_mul, mul_sub, one_mul, mul_assoc]

theorem kill_aux {G : Type} [Group G] (f : Q → ZMod l) (π : G →* Q) (hπ : Function.Surjective π)
    (n : ℕ) (hyp : ∀ (g : G) (hs : List G), hs.length = n →
      lin f (of (ZMod l) Q (π g) * pr π hs) = 0) :
    ∀ (ls : List (MonoidAlgebra (ZMod l) Q)) (qs : List G), (∀ a ∈ ls, aug a = 0) →
      qs.length + ls.length = n → ∀ b, lin f (b * pr π qs * ls.prod) = 0 := by
  intro ls
  induction ls with
  | nil =>
    intro qs _ hl b
    simp only [List.length_nil, add_zero] at hl
    rw [List.prod_nil, mul_one]
    induction b using MonoidAlgebra.induction_linear with
    | zero => rw [zero_mul, map_zero]
    | add x y hx hy => rw [add_mul, map_add, hx, hy, add_zero]
    | single q r =>
      obtain ⟨g, rfl⟩ := hπ q
      rw [single_eq, mul_assoc, lin_single_one_mul, hyp g qs hl, mul_zero]
  | cons a ls ih =>
    intro qs hε hl b
    have key : ∀ a' : MonoidAlgebra (ZMod l) Q,
        lin f (b * pr π qs * ((a' - single 1 (aug a')) * ls.prod)) = 0 := by
      intro a'
      induction a' using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        have e : x + y - single 1 (aug (x + y)) =
            (x - single 1 (aug x)) + (y - single 1 (aug y)) := by
          rw [map_add, single_add]; abel
        rw [e, add_mul, mul_add, map_add, hx, hy, add_zero]
      | single q r =>
        obtain ⟨g, rfl⟩ := hπ q
        have e1 : single (π g) r - single 1 (aug (single (π g) r)) =
            single 1 r * (of (ZMod l) Q (π g) - 1) := by
          rw [aug_single, mul_sub, mul_one, ← single_eq]
        have c' : ∀ X : MonoidAlgebra (ZMod l) Q,
            single 1 r * (pr π qs * X) = pr π qs * (single 1 r * X) := by
          intro X; rw [← mul_assoc, single_one_comm r (pr π qs), mul_assoc]
        have e2 : b * pr π qs * (single 1 r * (of (ZMod l) Q (π g) - 1) * ls.prod) =
            b * single 1 r * pr π (qs ++ [g]) * ls.prod := by
          rw [differenceProduct_append]
          simp only [mul_assoc, c']
        rw [e1, e2]
        exact ih (qs ++ [g]) (fun a' h' => hε a' (List.mem_cons_of_mem _ h'))
          (by simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢; omega) _
    have ha : aug a = 0 := hε a (by simp)
    have := key a
    rw [ha, single_zero, sub_zero] at this
    rw [List.prod_cons]
    exact this

theorem kill {G : Type} [Group G] (f : Q → ZMod l) (π : G →* Q) (hπ : Function.Surjective π)
    (n : ℕ) (hyp : ∀ (g : G) (hs : List G), hs.length = n →
      lin f (of (ZMod l) Q (π g) * pr π hs) = 0)
    (ls : List (MonoidAlgebra (ZMod l) Q)) (hε : ∀ a ∈ ls, aug a = 0) (hl : ls.length = n)
    (b : MonoidAlgebra (ZMod l) Q) : lin f (b * ls.prod) = 0 := by
  have := kill_aux f π hπ n hyp ls [] hε (by simpa using hl) b
  rwa [differenceProduct_nil, mul_one] at this

theorem dif_cross {H : Type} [Group H] (f : Q → ZMod l) (π : H →* Q)
    (E : H → MonoidAlgebra (ZMod l) Q) (u : MonoidAlgebra (ZMod l) Q)
    (hE : ∀ g h, E (g * h) = E g + of (ZMod l) Q (π g) * E h) (aE : ∀ h, aug (E h) = 0)
    (au : aug u = 0) : ∀ (hs : List H), hs ≠ [] →
      ∃ V : MonoidAlgebra (ZMod l) Q,
        (∃ ls : List (MonoidAlgebra (ZMod l) Q), (∀ a ∈ ls, aug a = 0) ∧
          ls.length = hs.length + 1 ∧ V = ls.prod) ∧
        ∀ y, IteratedRightDifference (fun y => lin f (E y * u)) hs y = lin f (of (ZMod l) Q (π y) * V)
  | [], h0 => absurd rfl h0
  | [h], _ => by
    refine ⟨E h * u, ⟨[E h, u], ?_, by simp, by simp⟩, fun y => ?_⟩
    · intro a ha
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl
      · exact aE h
      · exact au
    · show lin f (E (y * h) * u) - lin f (E y * u) = _
      rw [hE, add_mul, map_add, add_sub_cancel_left, mul_assoc]
  | h :: h' :: t, _ => by
    obtain ⟨V, ⟨ls, hls, hlen, hV⟩, hD⟩ := dif_cross f π E u hE aE au (h' :: t) (by simp)
    refine ⟨(of (ZMod l) Q (π h) - 1) * V,
      ⟨(of (ZMod l) Q (π h) - 1) :: ls, ?_, by simp [hlen], by rw [hV, List.prod_cons]⟩,
      fun y => ?_⟩
    · intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact aug_of_sub_one _
      · exact hls a ha
    · show IteratedRightDifference (fun y => lin f (E y * u)) (h' :: t) (y * h) -
        IteratedRightDifference (fun y => lin f (E y * u)) (h' :: t) y = _
      rw [hD, hD, ← map_sub]
      congr 1
      simp only [map_mul, sub_mul, mul_sub, one_mul, mul_assoc]

end GroupAlgebraDifferences
end G
end PadicSections
