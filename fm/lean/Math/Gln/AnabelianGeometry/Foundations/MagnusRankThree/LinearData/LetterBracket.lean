import Gln.AnabelianGeometry.Foundations.MagnusRankThree.LinearData.WordRotation

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

section
variable {E R : Type} [DecidableEq E] [Ring R]

omit [DecidableEq E] in
theorem mapDomain_cons_apply_nil (x : E) (f : List E →₀ R) : f.mapDomain (fun l => x :: l) [] = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨l, hl⟩
  exact List.cons_ne_nil _ _ hl

omit [DecidableEq E] in
theorem mapDomain_concat_apply_nil (x : E) (f : List E →₀ R) : f.mapDomain (fun l => l ++ [x]) [] = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨l, hl⟩
  simp at hl

omit [DecidableEq E] in
theorem list_eq_nil_or_exists_concat (w : List E) : w = [] ∨ ∃ m b, w = m ++ [b] := by
  rcases List.eq_nil_or_concat w with h | ⟨m, b, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨m, b, by simp [h]⟩

theorem apply_eq_zero_of_bracket_eq_add_bracket (x y : E) (hxy : x ≠ y) (c c' : List E →₀ R)
    (h : c.mapDomain (fun l => y :: l) - c.mapDomain (fun l => l ++ [y]) =
      (c'.mapDomain (fun l => x :: l) - c'.mapDomain (fun l => l ++ [x])) +
      (c'.mapDomain (fun l => y :: l) - c'.mapDomain (fun l => l ++ [y]))) :
    ∀ m : List E, (∃ a ∈ m, a ≠ x ∧ a ≠ y) → c m = 0 := by
  have h1 : (c - c').mapDomain (fun l => y :: l) - (c - c').mapDomain (fun l => l ++ [y]) =
      c'.mapDomain (fun l => x :: l) - c'.mapDomain (fun l => l ++ [x]) := by
    rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_sub, sub_sub_sub_comm, h]; abel
  have A := letter_eq_or_eq_of_commutator_eq y x (Ne.symm hxy) _ _ h1
  have B := letter_eq_or_eq_of_commutator_eq x y hxy _ _ h1.symm
  intro m ⟨a, ha, hax, hay⟩
  have e1 : (c - c') m = 0 := by
    by_contra hne
    rcases A m (Finsupp.mem_support_iff.2 hne) a ha with e | e
    · exact hay e
    · exact hax e
  have e2 : c' m = 0 := by
    by_contra hne
    rcases B m (Finsupp.mem_support_iff.2 hne) a ha with e | e
    · exact hax e
    · exact hay e
  rw [Finsupp.sub_apply, e2, sub_zero] at e1
  exact e1

theorem letterBracket_apply_eq_zero (P : E → Prop) (y : E) (hy : ¬ P y) (c : List E →₀ R)
    (hc : ∀ m : List E, (∃ a ∈ m, P a) → c m = 0) :
    ∀ w : List E, (∃ a ∈ w, P a) →
      (c.mapDomain (fun l => y :: l) - c.mapDomain (fun l => l ++ [y])) w = 0 := by
  intro w ⟨a, ha, hPa⟩
  have hL : c.mapDomain (fun l => y :: l) w = 0 := by
    cases w with
    | nil => exact mapDomain_cons_apply_nil y c
    | cons b m =>
      rw [mapDomain_cons_apply_cons]
      split_ifs with hb
      · subst hb
        rcases List.mem_cons.1 ha with e | e
        · exact absurd (e ▸ hPa) hy
        · exact hc m ⟨a, e, hPa⟩
      · rfl
  have hR : c.mapDomain (fun l => l ++ [y]) w = 0 := by
    rcases list_eq_nil_or_exists_concat w with rfl | ⟨m, b, rfl⟩
    · exact mapDomain_concat_apply_nil y c
    · rw [mapDomain_concat_apply_concat]
      split_ifs with hb
      · subst hb
        rcases List.mem_append.1 ha with e | e
        · exact hc m ⟨a, e, hPa⟩
        · rw [List.mem_singleton] at e; exact absurd (e ▸ hPa) hy
      · rfl
  rw [Finsupp.sub_apply, hL, hR, sub_zero]

end

end MagnusRankThree
end PadicSections
