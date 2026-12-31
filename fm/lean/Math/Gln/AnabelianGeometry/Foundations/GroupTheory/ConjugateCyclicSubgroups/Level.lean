import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.ConjugateCyclicSubgroups.Statement
import Gln.AnabelianGeometry.Foundations.GroupTheory.ConjugateCyclicSubgroups.LevelStatement

noncomputable section

namespace PadicSections
namespace G

private lemma finite_quotient_comap {Q R : Type} [Group Q] [Group R] (f : R →* Q)
    (N : Subgroup Q) [N.Normal] [Finite (Q ⧸ N)] :
    Finite (R ⧸ N.comap f) := by
  refine Finite.of_injective (fun r : R ⧸ N.comap f =>
    QuotientGroup.map (N.comap f) N f le_rfl r) ?_
  intro a c h
  induction a using QuotientGroup.induction_on with
  | H a =>
  induction c using QuotientGroup.induction_on with
  | H c =>
  change (QuotientGroup.mk (f a) : Q ⧸ N) = QuotientGroup.mk (f c) at h
  rw [QuotientGroup.eq] at h ⊢
  simpa [Subgroup.mem_comap] using h

private lemma comapQuotient_conj {A B : Type} [Group A] [Group B] (f : A →* B) {u v : A}
    (h : IsConj u v) : IsConj (f u) (f v) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨Units.map f c, by simpa using hc.map f⟩

theorem conjugateProLAcrossLevels_holds : ConjugateProLAcrossLevels := by
  intro hF hL P _ _ _ _ _ _ Lv b hcl x x' H
  have : CompactSpace (Lv b) := isCompact_iff_compactSpace.mp hcl.isCompact
  refine hL (Lv b) x x' ?_
  intro N _ hN
  obtain ⟨b', hle, y, y', hx, hx', hch⟩ := H N hN
  have : Finite (Lv b ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  have : Finite (Lv b' ⧸ N.comap (Subgroup.inclusion hle)) :=
    finite_quotient_comap (Subgroup.inclusion hle) N
  have hc := hF _ _ _ hch
  have hd := comapQuotient_conj (QuotientGroup.map (N.comap (Subgroup.inclusion hle)) N
    (Subgroup.inclusion hle) le_rfl) hc
  simp only [QuotientGroup.map_mk] at hd
  exact ((comapQuotient_conj (QuotientGroup.mk' N) hx).trans hd).trans (comapQuotient_conj (QuotientGroup.mk' N) hx').symm

end G
end PadicSections

end
