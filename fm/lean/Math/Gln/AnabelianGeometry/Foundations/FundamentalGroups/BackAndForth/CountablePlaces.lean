import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.PlacesBelow
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.Main

namespace PadicSections
namespace G

open PadicSections.B Cardinal

theorem countable_of_isAlgebraicOverFiniteField (k : Type) [Field k] (hk : PadicSections.V.IsAlgebraicOverFiniteField k) : Countable k := by
  classical
  have : Countable (Polynomial ℤ) :=
    Function.Injective.countable (f := fun p : Polynomial ℤ =>
      (⟨p.support, p.coeff, fun _ => Polynomial.mem_support_iff⟩ : ℕ →₀ ℤ))
      (fun p q h => Polynomial.ext fun n => DFunLike.congr_fun h n)
  have hsub : (Set.univ : Set k) ⊆
      ⋃ p : Polynomial ℤ, {x : k | p.Monic ∧ Polynomial.aeval x p = 0} := by
    intro x _
    obtain ⟨p, hm, hp⟩ := hk x
    exact Set.mem_iUnion.2 ⟨p, hm, by rw [Polynomial.aeval_def]; exact hp⟩
  refine Set.countable_univ_iff.1 (Set.Countable.mono hsub (Set.countable_iUnion fun p => ?_))
  by_cases hm : p.Monic
  · have h0 : p.map (algebraMap ℤ k) ≠ 0 := (hm.map _).ne_zero
    refine ((p.map (algebraMap ℤ k)).roots.toFinset.finite_toSet.subset ?_).countable
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    rw [Polynomial.mem_roots h0, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hx.2
  · exact (Set.finite_empty.subset fun x hx => (hm hx.1).elim).countable

theorem countable_of_isFunField (k L : Type) [Field k] [Field L] [Algebra k L] [Countable k]
    (hF : IsFunField k L) : Countable L := by
  obtain ⟨s, hs⟩ := hF.1
  have h1 : #(IntermediateField.adjoin k (s : Set L)) ≤ ℵ₀ :=
    (IntermediateField.cardinalMk_adjoin_le k _).trans
      (sup_le (sup_le (Cardinal.mk_le_aleph0) (Cardinal.mk_le_aleph0)) le_rfl)
  rw [hs] at h1
  have : Countable (⊤ : IntermediateField k L) := Cardinal.mk_le_aleph0_iff.1 h1
  exact Countable.of_equiv _ (IntermediateField.topEquiv : (⊤ : IntermediateField k L) ≃ₐ[k] L).toEquiv

theorem placesCountable_holds : PlacesCountable := by
  intro k L _ _ _ hac hk hF
  have := hac
  have := countable_of_isAlgebraicOverFiniteField k hk
  have := countable_of_isFunField k L hF
  have hc : (Set.univ : Set (HPlace k L)).Countable := by
    refine (Set.countable_iUnion fun f : L => (OOpMvB_fin_pole hF f).countable).mono ?_
    intro P _
    by_contra h
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at h
    exact P.2.2 (eq_top_iff.2 fun f _ => h f)
  exact Set.countable_univ_iff.1 hc

end G
end PadicSections
