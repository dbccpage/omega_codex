import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.FrobeniusExistenceStatement

noncomputable section

namespace PadicSections
namespace G

variable {K : Type} [Field K]

theorem exists_galois_pow_apply_eq_self₂ (σ : HE.GK K) (a : HE.Cl K) : ∃ N : ℕ, 1 ≤ N ∧ (σ ^ N) a = a := by
  have hi : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have h0 : minpoly K a ≠ 0 := minpoly.ne_zero hi
  let S := (minpoly K a).rootSet (HE.Cl K)
  have hS : S.Finite := Polynomial.rootSet_finite _ _
  haveI : Finite S := hS.to_subtype
  have hmem : ∀ k : ℕ, (σ ^ k) a ∈ S := by
    intro k
    rw [Polynomial.mem_rootSet]
    refine ⟨h0, ?_⟩
    rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]
  let f : ℕ → S := fun k => ⟨(σ ^ k) a, hmem k⟩
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hf' : (σ ^ i) a = (σ ^ j) a := congrArg Subtype.val hf
  have key : ∀ i j : ℕ, i < j → (σ ^ i) a = (σ ^ j) a → ∃ N : ℕ, 1 ≤ N ∧ (σ ^ N) a = a := by
    intro i j hlt he
    refine ⟨j - i, by omega, ?_⟩
    apply (σ ^ i).injective
    rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, he]
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h hf'
  · exact key j i h hf'.symm

end G
end PadicSections
