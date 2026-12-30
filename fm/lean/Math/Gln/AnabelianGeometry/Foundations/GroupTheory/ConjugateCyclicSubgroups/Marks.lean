import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.ConjugateCyclicSubgroups.Statement

namespace PadicSections
namespace G

private lemma exists_conj_mem_zpowers_of_marks_eq {Ga : Type} [Group Ga] [Finite Ga] (x y : Ga)
    (hc : ∀ H : Subgroup Ga, Nat.card (MulAction.fixedBy (Ga ⧸ H) x) =
      Nat.card (MulAction.fixedBy (Ga ⧸ H) y)) :
    ∃ g : Ga, g⁻¹ * x * g ∈ Subgroup.zpowers y := by
  have hy : (QuotientGroup.mk 1 : Ga ⧸ Subgroup.zpowers y) ∈
      MulAction.fixedBy (Ga ⧸ Subgroup.zpowers y) y := by
    rw [MulAction.mem_fixedBy, MulAction.Quotient.smul_mk, QuotientGroup.eq]
    simp [Subgroup.mem_zpowers]
  have hpos : 0 < Nat.card (MulAction.fixedBy (Ga ⧸ Subgroup.zpowers y) x) := by
    rw [hc]
    exact Nat.card_pos_iff.mpr ⟨⟨⟨_, hy⟩⟩, inferInstance⟩
  obtain ⟨⟨q, hq⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  induction q using QuotientGroup.induction_on with
  | H g =>
    refine ⟨g, ?_⟩
    rw [MulAction.mem_fixedBy, MulAction.Quotient.smul_mk, QuotientGroup.eq] at hq
    have h2 := Subgroup.inv_mem _ hq
    simpa [mul_assoc] using h2

theorem zpowersConjugateOfMarks_holds : PadicSections.G.ZpowersConjugateOfMarks := by
  intro Ga _ _ x y hc
  obtain ⟨g, hg⟩ := exists_conj_mem_zpowers_of_marks_eq x y hc
  obtain ⟨h, hh⟩ := exists_conj_mem_zpowers_of_marks_eq y x (fun H => (hc H).symm)
  refine ⟨g⁻¹, ?_⟩
  have hle : Subgroup.zpowers (g⁻¹ * x * g⁻¹⁻¹) ≤ Subgroup.zpowers y := by
    rw [Subgroup.zpowers_le, inv_inv]; exact hg
  apply Subgroup.eq_of_le_of_card_ge hle
  have e1 : orderOf (h⁻¹ * y * h) = orderOf y := by
    have := (MulAut.conj h⁻¹).orderOf_eq y
    simpa [MulAut.conj_apply] using this
  have e2 : orderOf (g⁻¹ * x * g⁻¹⁻¹) = orderOf x := by
    have := (MulAut.conj g⁻¹).orderOf_eq x
    simpa [MulAut.conj_apply] using this
  have hle2 : Subgroup.zpowers (h⁻¹ * y * h) ≤ Subgroup.zpowers x := by
    rw [Subgroup.zpowers_le]; exact hh
  have c2 := Subgroup.card_le_of_le hle2
  rw [Nat.card_zpowers, Nat.card_zpowers, e1] at c2
  rw [Nat.card_zpowers, Nat.card_zpowers, e2]
  exact c2

end G
end PadicSections
