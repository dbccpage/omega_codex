import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.FixedClassStatements
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.PadicExponentBound
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.ActionOfPowers
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.IdentityOnTorsion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.PicardTorsion

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem exists_iterate_eq_self_on_pic0_torsion {k F : Type} [Field k] [Field F] [Algebra k F] (f : PicardZero k F →+ PicardZero k F)
    (hf : Function.Injective f) (r : ℕ) (hfin : Finite (Pic0Tors k F r)) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ x : PicardZero k F, r • x = 0 → (⇑f)^[M] x = x := by
  have hmem : ∀ (i : ℕ) (x : PicardZero k F), r • x = 0 → r • (⇑f)^[i] x = 0 := by
    intro i x hx
    induction i with
    | zero => simpa using hx
    | succ i ih => rw [Function.iterate_succ_apply', ← map_nsmul, ih, map_zero]
  let Φ : ℕ → (Pic0Tors k F r → Pic0Tors k F r) := fun i x => ⟨(⇑f)^[i] x, hmem i x x.2⟩
  obtain ⟨i, j, hij, hΦ⟩ := Finite.exists_ne_map_eq_of_infinite Φ
  wlog h : i < j generalizing i j
  · exact this j i hij.symm hΦ.symm (by omega)
  refine ⟨j - i, by omega, fun x hx => ?_⟩
  have := congrArg Subtype.val (congrFun hΦ ⟨x, hx⟩)
  simp only [Φ] at this
  apply (hf.iterate i)
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le]
  exact this.symm

end G
end PadicSections

end
