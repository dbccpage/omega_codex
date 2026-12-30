import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PRank.TorsionClassNumbers

namespace PadicSections
namespace G

private def bTorsPowSub (A : Type) [AddCommGroup A] (p : ℕ) : AddSubgroup A where
  carrier := {x : A | p • x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_add, ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_neg, ha, neg_zero]

theorem pTorsionCardPrimePow_holds : PTorsionCardPrimePow := by
  intro A _ p hp hfin
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (bTorsPowSub A p) := hfin.to_subtype
  have : Finite (Multiplicative (bTorsPowSub A p)) := inferInstanceAs (Finite (bTorsPowSub A p))
  have hpg : IsPGroup p (Multiplicative (bTorsPowSub A p)) := by
    intro g
    refine ⟨1, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, pow_one, toAdd_one]
    apply Subtype.ext
    have h2 : p • ((Multiplicative.toAdd g : bTorsPowSub A p) : A) = 0 := (Multiplicative.toAdd g).2
    simpa using h2
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 hpg
  exact ⟨n, hn⟩

end G
end PadicSections
