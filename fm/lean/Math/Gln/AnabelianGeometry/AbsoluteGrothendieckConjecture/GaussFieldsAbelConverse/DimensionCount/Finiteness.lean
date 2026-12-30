import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityStatements
import Gln.ForMathlib.Compatibility.MemLp

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

theorem finiteDimensional_finrank_le_of_not_linearIndependent {K L : Type} [Field K] [Field L] [Algebra K L] (n0 : ℕ)
    (h : ∀ b : Fin (n0 + 1) → L, ¬ LinearIndependent K b) :
    FiniteDimensional K L ∧ Module.finrank K L ≤ n0 := by
  have hli : ∀ (n : ℕ) (b : Fin n → L), LinearIndependent K b → n ≤ n0 := by
    intro n b hb
    by_contra hn
    have hn' : n0 + 1 ≤ n := Nat.lt_of_not_le hn
    exact h _ (hb.comp (Fin.castLE hn') (Fin.castLE_injective hn'))
  have hfd : FiniteDimensional K L := by
    refine Module.rank_lt_aleph0_iff.mp ?_
    refine lt_of_le_of_lt (rank_le (n := n0) fun s hs => ?_) (Cardinal.nat_lt_aleph0 n0)
    exact hli s.card _ (hs.comp _ s.equivFin.symm.injective)
  exact ⟨hfd, hli _ _ (Module.finBasis K L).linearIndependent⟩

theorem exists_pow_expChar_pow_mem_separableClosure {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (p : ℕ) [ExpChar K p] : ∃ e, ∀ z : L, z ^ p ^ e ∈ separableClosure K L := by
  haveI : FiniteDimensional (separableClosure K L) L :=
    Module.Finite.of_restrictScalars_finite K (separableClosure K L) L
  haveI : ExpChar (separableClosure K L) p :=
    expChar_of_injective_algebraMap (algebraMap K _).injective p
  obtain ⟨e, he⟩ :=
    (IsPurelyInseparable.hasExponent_iff' (separableClosure K L) L p).mp inferInstance
  refine ⟨e, fun z => ?_⟩
  obtain ⟨y, hy⟩ := he z
  rw [← hy]
  exact y.2

end AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

end
