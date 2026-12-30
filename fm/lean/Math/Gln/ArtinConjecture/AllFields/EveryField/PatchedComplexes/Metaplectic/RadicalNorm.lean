import Mathlib
namespace ArtinAllFields.EF.Sh.Meta.IdeleCharacterComponents
variable {q : ℕ}

open Polynomial IntermediateField in
theorem exists_radical {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (k : IntermediateField F Ω) (fd : FiniteDimensional F k) (odd : Odd q) {d : k}
    (irr : Irreducible (X ^ q - Polynomial.C d)) {y : Ω} (hy : y ^ q = d) : ∃ (L : IntermediateField F Ω) (h : k ≤ L) (b : L), FiniteDimensional F L ∧ b.1 = y ∧
      (letI := (inclusion h).toRingHom.toAlgebra; Algebra.norm k b) = d := by
  have mo := monic_X_pow_sub_C d odd.pos.ne'
  have root : aeval y (X ^ q - Polynomial.C d) = 0 := by simp [hy]
  have int : IsIntegral k y := ⟨_, mo, root⟩
  have := adjoin.finiteDimensional int
  have fin : FiniteDimensional F k⟮y⟯ := Module.Finite.trans k k⟮y⟯
  have key (a : Algebra k k⟮y⟯) (e : a = k⟮y⟯.algebra') : @Algebra.norm k k⟮y⟯ _ _ a (AdjoinSimple.gen k y) = d := by
    subst e
    rw [← adjoin.powerBasis_gen int, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen, minpoly_gen, adjoin.powerBasis_dim,
      ← minpoly.eq_of_irreducible_of_monic irr root mo, natDegree_X_pow_sub_C, odd.neg_one_pow]
    simp [odd.pos.ne]
  exact ⟨k⟮y⟯.restrictScalars F, fun x m => k⟮y⟯.algebraMap_mem ⟨x, m⟩, (adjoin.powerBasis int).gen, fin, rfl,
    key _ (Algebra.algebra_ext _ _ fun _ => rfl)⟩

end ArtinAllFields.EF.Sh.Meta.IdeleCharacterComponents
