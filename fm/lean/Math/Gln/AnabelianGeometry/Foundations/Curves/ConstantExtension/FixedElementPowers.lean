import Mathlib


noncomputable section

namespace PadicSections
namespace G
namespace FixedElementsPurelyInseparable



theorem fix_pow {B Om : Type} [Field B] [Field Om] [Algebra B Om] [IsAlgClosed Om]
    [Algebra.IsAlgebraic B Om] (q : ℕ) [ExpChar B q] {y : Om}
    (hy : ∀ σ : Om ≃ₐ[B] Om, σ y = y) : ∃ n : ℕ, y ^ q ^ n ∈ (algebraMap B Om).range := by
  classical
  have : IsAlgClosure B Om := ⟨inferInstance, inferInstance⟩
  have hint : IsIntegral B y := Algebra.IsIntegral.isIntegral y
  rw [← minpoly.natSepDegree_eq_one_iff_pow_mem q, Polynomial.natSepDegree_eq_of_isAlgClosed Om]
  have hset : ((minpoly B y).aroots Om).toFinset = {y} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun z hz => ?_⟩
    · rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
      exact ⟨minpoly.ne_zero hint, minpoly.aeval B y⟩
    · rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hz
      have he : minpoly B y = minpoly B z :=
        minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hz.2 (minpoly.monic hint)
      obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (x := z) (y := y)).1 he.symm
      rw [← hσ]
      show σ • y = y
      rw [AlgEquiv.smul_def]
      exact hy σ
  rw [hset, Finset.card_singleton]

theorem exM {B Om : Type} [Field B] [Field Om] [Algebra B Om] [IsAlgClosed Om]
    [Algebra.IsAlgebraic B Om] (S : Finset Om) :
    ∃ M : IntermediateField B Om, FiniteDimensional B M ∧ Normal B M ∧
      ∀ σ : Om ≃ₐ[B] Om, ∀ x ∈ S, σ x ∈ M := by
  classical
  set p : Polynomial B := ∏ s ∈ S, minpoly B s with hp
  have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ =>
    minpoly.ne_zero (Algebra.IsIntegral.isIntegral s)
  refine ⟨IntermediateField.adjoin B (p.rootSet Om), ?_, ?_, fun σ x hx => ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  · exact Normal.of_isSplittingField (p := p)
      (hFEp := IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _))
  · refine IntermediateField.subset_adjoin B _ ?_
    rw [Polynomial.mem_rootSet]
    refine ⟨hp0, ?_⟩
    have h1 : Polynomial.aeval x p = 0 := by
      rw [hp, map_prod]
      exact Finset.prod_eq_zero hx (minpoly.aeval B x)
    rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, h1, map_zero]

end FixedElementsPurelyInseparable
end G
end PadicSections
