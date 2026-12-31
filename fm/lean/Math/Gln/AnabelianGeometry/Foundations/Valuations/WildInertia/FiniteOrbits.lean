import Gln.AnabelianGeometry.Foundations.Valuations.WildInertia.LagrangeResolvents

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem exists_closureAut_pow_apply_eq_of_isAlgebraic (hal : Algebra.IsAlgebraic E A) (g : GaloisClosureAutGroup E A) (a : A) :
    ∃ m : ℕ, 1 ≤ m ∧ (g ^ m) a = a := by
  have hi : IsIntegral E a := (hal.isAlgebraic a).isIntegral
  have hP : minpoly E a ≠ 0 := minpoly.ne_zero hi
  let f : ℕ → (minpoly E a).rootSet A := fun k => ⟨(g ^ k) a, by
    rw [Polynomial.mem_rootSet]
    refine ⟨hP, ?_⟩
    have := Polynomial.aeval_algHom_apply ((g ^ k : GaloisClosureAutGroup E A).toAlgHom) a (minpoly E a)
    simp only [AlgEquiv.coe_toAlgHom] at this
    rw [this, minpoly.aeval, map_zero]⟩
  have key : ∀ i j : ℕ, i < j → (g ^ i) a = (g ^ j) a → ∃ m : ℕ, 1 ≤ m ∧ (g ^ m) a = a := by
    intro i j hij he
    refine ⟨j - i, by omega, ?_⟩
    apply (g ^ i).injective
    rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le, he]
  obtain ⟨x, y, hxy, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hf' : (g ^ x) a = (g ^ y) a := congrArg Subtype.val hf
  rcases lt_or_gt_of_ne hxy with h | h
  · exact key x y h hf'
  · exact key y x h hf'.symm

end G
end PadicSections
