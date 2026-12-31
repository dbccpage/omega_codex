import Gln.AnabelianGeometry.Foundations.MagnusRankThree.LinearData.ThreeLetterReplacement

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

section
variable {E R : Type} [DecidableEq E] [Ring R]

theorem letterBracket_three_letters_vanishing (x y z : E) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (c1 c2 c5 c6 : List E →₀ R)
    (hA1 : ∀ m : List E, (∃ a ∈ m, a ≠ x ∧ a ≠ y) → c1 m = 0)
    (hA2 : ∀ m : List E, (∃ a ∈ m, a ≠ x ∧ a ≠ z) → c2 m = 0)
    (hX : ∀ k, c1 (List.replicate k x) = 0)
    (h5 : (c1.mapDomain (fun l => y :: l) - c1.mapDomain (fun l => l ++ [y])) +
      (c2.mapDomain (fun l => z :: l) - c2.mapDomain (fun l => l ++ [z])) =
      (c5.mapDomain (fun l => y :: l) - c5.mapDomain (fun l => l ++ [y])) +
      (c5.mapDomain (fun l => z :: l) - c5.mapDomain (fun l => l ++ [z])))
    (h6 : (c5.mapDomain (fun l => y :: l) - c5.mapDomain (fun l => l ++ [y])) +
      (c5.mapDomain (fun l => z :: l) - c5.mapDomain (fun l => l ++ [z])) =
      (c6.mapDomain (fun l => x :: l) - c6.mapDomain (fun l => l ++ [x])) +
      (c6.mapDomain (fun l => y :: l) - c6.mapDomain (fun l => l ++ [y])) +
      (c6.mapDomain (fun l => z :: l) - c6.mapDomain (fun l => l ++ [z]))) :
    c1.mapDomain (fun l => y :: l) - c1.mapDomain (fun l => l ++ [y]) = 0 := by
  have hb : ∀ w : List E, y ∈ w →
      (c2.mapDomain (fun l => z :: l) - c2.mapDomain (fun l => l ++ [z])) w = 0 :=
    fun w hw => letterBracket_apply_eq_zero (fun a => a ≠ x ∧ a ≠ z) z (by simp) c2 hA2 w
      ⟨y, hw, hxy.symm, hyz⟩
  have ha : ∀ w : List E, z ∈ w →
      (c1.mapDomain (fun l => y :: l) - c1.mapDomain (fun l => l ++ [y])) w = 0 :=
    fun w hw => letterBracket_apply_eq_zero (fun a => a ≠ x ∧ a ≠ y) y (by simp) c1 hA1 w
      ⟨z, hw, hxz.symm, hyz.symm⟩
  have hrep := letterBracket_replace_letter x y z hxy hxz hyz c5 c6 h6
  have hii : ∀ p s : List E, y ∈ s →
      (c1.mapDomain (fun l => y :: l) - c1.mapDomain (fun l => l ++ [y])) (p ++ y :: s) = 0 := by
    intro p s hs
    have e := congrArg (fun F : List E →₀ R => F (p ++ y :: s)) h5
    have e' := congrArg (fun F : List E →₀ R => F (p ++ z :: s)) h5
    simp only [Finsupp.add_apply] at e e'
    rw [hb _ (by simp), add_zero] at e
    rw [ha _ (by simp), hb _ (by simp [hs]), add_zero] at e'
    rw [e, ← Finsupp.add_apply, hrep, Finsupp.add_apply, ← e']
  have hcY : ∀ m : List E, y ∉ m → c1 m = 0 := by
    intro m hm
    by_cases hbad : ∃ a ∈ m, a ≠ x ∧ a ≠ y
    · exact hA1 m hbad
    · push_neg at hbad
      have hall : ∀ a ∈ m, a = x := by
        intro a ha'
        by_contra hne
        exact hm (hbad a ha' hne ▸ ha')
      rw [List.eq_replicate_iff.2 ⟨rfl, hall⟩]
      exact hX _
  ext w
  rw [Finsupp.zero_apply]
  by_cases hQ : ∃ p s, w = p ++ y :: s ∧ y ∈ s
  · obtain ⟨p, s, rfl, hs⟩ := hQ
    exact hii p s hs
  have hL : c1.mapDomain (fun l => y :: l) w = 0 := by
    cases w with
    | nil => exact mapDomain_cons_apply_nil y c1
    | cons b m =>
      rw [mapDomain_cons_apply_cons]
      split_ifs with hby
      · subst hby
        exact hcY m (fun hm => hQ ⟨[], m, rfl, hm⟩)
      · rfl
  have hR : c1.mapDomain (fun l => l ++ [y]) w = 0 := by
    rcases list_eq_nil_or_exists_concat w with rfl | ⟨m, b, rfl⟩
    · exact mapDomain_concat_apply_nil y c1
    · rw [mapDomain_concat_apply_concat]
      split_ifs with hby
      · subst hby
        refine hcY m (fun hm => hQ ?_)
        obtain ⟨p, s, rfl⟩ := List.append_of_mem hm
        exact ⟨p, s ++ [b], by simp, by simp⟩
      · rfl
  rw [Finsupp.sub_apply, hL, hR, sub_zero]

end

end MagnusRankThree
end PadicSections
