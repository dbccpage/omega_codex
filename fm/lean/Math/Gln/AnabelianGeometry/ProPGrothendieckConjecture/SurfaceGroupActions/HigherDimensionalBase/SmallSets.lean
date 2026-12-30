import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open MvPolynomial

theorem smallSet_mono {k : Type} : ∀ (d : ℕ) (N N' : Set (Fin d → k)), N ⊆ N' → IsSmallSet d N' → IsSmallSet d N
  | 0, _, _, h, h' => Set.subset_eq_empty h h'
  | d + 1, N, N', h, h' => by
    refine Set.Countable.mono (fun a ha => ?_) h'
    exact fun hb => ha <| smallSet_mono d _ _ (fun y hy => h hy) hb

theorem smallSet_iUnion {k : Type} (I : Type) [Countable I] :
    ∀ (d : ℕ) (N : I → Set (Fin d → k)), (∀ i, IsSmallSet d (N i)) → IsSmallSet d (⋃ i, N i)
  | 0, _, h => Set.iUnion_eq_empty.2 h
  | d + 1, N, h => by
    refine Set.Countable.mono (fun a ha => ?_) (Set.countable_iUnion h)
    by_contra hb
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hb
    refine ha (smallSet_mono d _ _ (fun y hy => ?_) (smallSet_iUnion I d _ hb))
    simpa using hy

theorem not_smallSet_univ {k : Type} [Uncountable k] : ∀ d : ℕ, ¬ IsSmallSet d (Set.univ : Set (Fin d → k))
  | 0 => fun h => Set.empty_ne_univ (Eq.symm h)
  | d + 1 => fun h => by
    refine Set.not_countable_univ (α := k) (Set.Countable.mono (fun a _ => ?_) h)
    exact not_smallSet_univ d

theorem smallSet_zeroLocus {k : Type} [Field k] :
    ∀ (d : ℕ) (f : MvPolynomial (Fin d) k), f ≠ 0 → IsSmallSet d {y | eval y f = 0}
  | 0, f, hf => by
    refine Set.eq_empty_iff_forall_notMem.2 fun y hy => hf ?_
    rw [eq_C_of_isEmpty f] at hy ⊢
    simp only [Set.mem_ofPred_eq, eval_C] at hy
    rw [hy, C_0]
  | d + 1, f, hf => by
    have hF : finSuccEquiv k d f ≠ 0 := by simpa using hf
    have h1 : {a : k | Polynomial.eval (C a) (finSuccEquiv k d f) = 0}.Finite :=
      (Polynomial.finite_setOfPred_isRoot hF).preimage (C_injective (Fin d) k).injOn
    refine Set.Countable.mono (fun a ha => ?_) h1.countable
    by_contra hb
    refine ha (smallSet_mono d _ _ (fun y hy => ?_) (smallSet_zeroLocus d _ hb))
    simp only [Set.mem_ofPred_eq] at hy ⊢
    rw [eval_eq_eval_mv_eval', Polynomial.eval_map] at hy
    rw [← Polynomial.eval₂_at_apply, eval_C]
    exact hy

theorem smallSet_preimage_comp {k : Type} (σ : k ≃ k) :
    ∀ (d : ℕ) (N : Set (Fin d → k)), IsSmallSet d N → IsSmallSet d {y | σ ∘ y ∈ N}
  | 0, N, h => by
    have h' : N = ∅ := h
    subst h'
    exact rfl
  | d + 1, N, h => by
    refine Set.Countable.mono (fun a ha => ?_) (Set.Countable.preimage h σ.injective)
    refine fun hb => ha <| smallSet_mono d _ _ (fun y hy => ?_) (smallSet_preimage_comp σ d _ hb)
    simp only [Set.mem_ofPred_eq] at hy ⊢
    rwa [Fin.comp_cons] at hy

theorem sml_holds₂ : SmallSetProperties := fun _ _ _ _ _ d =>
  ⟨not_smallSet_univ d, smallSet_mono d, fun I _ => smallSet_iUnion I d, smallSet_zeroLocus d, fun σ => smallSet_preimage_comp σ d⟩

end ProPGrothendieck.SurfaceActionLimitTower.M
