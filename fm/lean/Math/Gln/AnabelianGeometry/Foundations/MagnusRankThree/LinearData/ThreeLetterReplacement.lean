import Gln.AnabelianGeometry.Foundations.MagnusRankThree.LinearData.LetterBracket

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

section
variable {E R : Type} [DecidableEq E] [Ring R]

theorem letterBracket_replace_letter (x y z : E) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (c c' : List E →₀ R)
    (h : (c.mapDomain (fun l => y :: l) - c.mapDomain (fun l => l ++ [y])) +
      (c.mapDomain (fun l => z :: l) - c.mapDomain (fun l => l ++ [z])) =
      (c'.mapDomain (fun l => x :: l) - c'.mapDomain (fun l => l ++ [x])) +
      (c'.mapDomain (fun l => y :: l) - c'.mapDomain (fun l => l ++ [y])) +
      (c'.mapDomain (fun l => z :: l) - c'.mapDomain (fun l => l ++ [z]))) :
    ∀ p s : List E,
      ((c.mapDomain (fun l => y :: l) - c.mapDomain (fun l => l ++ [y])) +
        (c.mapDomain (fun l => z :: l) - c.mapDomain (fun l => l ++ [z]))) (p ++ y :: s) =
      ((c.mapDomain (fun l => y :: l) - c.mapDomain (fun l => l ++ [y])) +
        (c.mapDomain (fun l => z :: l) - c.mapDomain (fun l => l ++ [z]))) (p ++ z :: s) := by
  have h2 : c.mapDomain (fun l => y :: l) + c.mapDomain (fun l => z :: l) -
      c'.mapDomain (fun l => x :: l) - c'.mapDomain (fun l => y :: l) -
      c'.mapDomain (fun l => z :: l) =
      c.mapDomain (fun l => l ++ [y]) + c.mapDomain (fun l => l ++ [z]) -
      c'.mapDomain (fun l => l ++ [x]) - c'.mapDomain (fun l => l ++ [y]) -
      c'.mapDomain (fun l => l ++ [z]) := by
    rw [← sub_eq_zero] at h ⊢
    convert h using 1
    abel
  let T : List E → R := fun w => (c.mapDomain (fun l => y :: l) + c.mapDomain (fun l => z :: l) -
      c'.mapDomain (fun l => x :: l) - c'.mapDomain (fun l => y :: l) -
      c'.mapDomain (fun l => z :: l)) w
  have hL : ∀ b m, T (b :: m) = (if b = y then c m else 0) + (if b = z then c m else 0) -
      (if b = x then c' m else 0) - (if b = y then c' m else 0) - (if b = z then c' m else 0) := by
    intro b m
    simp only [T, Finsupp.sub_apply, Finsupp.add_apply, mapDomain_cons_apply_cons]
  have hR : ∀ b m, T (m ++ [b]) = (if b = y then c m else 0) + (if b = z then c m else 0) -
      (if b = x then c' m else 0) - (if b = y then c' m else 0) - (if b = z then c' m else 0) := by
    intro b m
    simp only [T]
    rw [h2]
    simp only [Finsupp.sub_apply, Finsupp.add_apply, mapDomain_concat_apply_concat]
  have hrot := apply_append_comm_of_rotate T (fun b m => by rw [hL, hR])
  have hyz' : ∀ m, T (y :: m) = T (z :: m) := by
    intro m
    rw [hL, hL]
    simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  have hrep : ∀ p s, T (p ++ y :: s) = T (p ++ z :: s) := by
    intro p s
    rw [hrot p (y :: s), List.cons_append, hyz', ← List.cons_append, hrot]
  have hc : ∀ m, c m = T (y :: m) - T (x :: m) := by
    intro m
    rw [hL, hL]
    simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  have hcr : ∀ p s, c (p ++ y :: s) = c (p ++ z :: s) := by
    intro p s
    rw [hc, hc]
    have e1 := hrep (y :: p) s
    have e2 := hrep (x :: p) s
    rw [List.cons_append, List.cons_append] at e1 e2
    rw [e1, e2]
  intro p s
  have hLp : (c.mapDomain (fun l => y :: l) + c.mapDomain (fun l => z :: l)) (p ++ y :: s) =
      (c.mapDomain (fun l => y :: l) + c.mapDomain (fun l => z :: l)) (p ++ z :: s) := by
    cases p with
    | nil =>
      simp only [List.nil_append, Finsupp.add_apply, mapDomain_cons_apply_cons]
      simp [hyz, hyz.symm]
    | cons b q =>
      simp only [List.cons_append, Finsupp.add_apply, mapDomain_cons_apply_cons]
      rw [hcr]
  have hRp : (c.mapDomain (fun l => l ++ [y]) + c.mapDomain (fun l => l ++ [z])) (p ++ y :: s) =
      (c.mapDomain (fun l => l ++ [y]) + c.mapDomain (fun l => l ++ [z])) (p ++ z :: s) := by
    rcases list_eq_nil_or_exists_concat s with rfl | ⟨s', b, rfl⟩
    · simp only [Finsupp.add_apply, mapDomain_concat_apply_concat]
      simp [hyz, hyz.symm]
    · have e1 : p ++ y :: (s' ++ [b]) = (p ++ y :: s') ++ [b] := by simp
      have e2 : p ++ z :: (s' ++ [b]) = (p ++ z :: s') ++ [b] := by simp
      rw [e1, e2]
      simp only [Finsupp.add_apply, mapDomain_concat_apply_concat]
      rw [hcr]
  have e : ∀ w, ((c.mapDomain (fun l => y :: l) - c.mapDomain (fun l => l ++ [y])) +
      (c.mapDomain (fun l => z :: l) - c.mapDomain (fun l => l ++ [z]))) w =
      (c.mapDomain (fun l => y :: l) + c.mapDomain (fun l => z :: l)) w -
      (c.mapDomain (fun l => l ++ [y]) + c.mapDomain (fun l => l ++ [z])) w := by
    intro w
    simp only [Finsupp.add_apply, Finsupp.sub_apply]
    abel
  rw [e, e, hLp, hRp]

end

end MagnusRankThree
end PadicSections
