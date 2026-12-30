import Gln.AnabelianGeometry.Foundations.Valuations.WildInertia.ClosedConditions

namespace PadicSections
namespace G

variable (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

theorem wildInertiaCompactness_holds : WildInertiaCompactness p ka E A := by
  intro hS W x D c hfin
  obtain ⟨-, -, -, -, hcl⟩ := hS
  have hal : Algebra.IsAlgebraic E A := hcl.isAlgebraic
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have hK : IsCompact (Set.pi Set.univ fun a : A => (minpoly E a).rootSet A) :=
    isCompact_univ_pi fun a => (Polynomial.rootSet_finite _ _).isCompact
  have hFK : {f : A → A | WildInertiaAllPairsCondition E W f} ⊆ Set.pi Set.univ fun a : A => (minpoly E a).rootSet A := by
    intro f hf a _
    obtain ⟨u, hu, -⟩ := exists_isWildInertiaElement_of_allPairsCondition hal hf
    rw [← hu]
    exact closureAut_apply_mem_rootSet_minpoly hal u a
  have hFc : IsCompact {f : A → A | WildInertiaAllPairsCondition E W f} :=
    hK.of_isClosed_subset (isClosed_wildInertiaAllPairsCondition E W) hFK
  let t : D → Set (A → A) := fun i => {f | x (f i.1.1) = f (c i.1)}
  have htc : ∀ i, IsClosed (t i) := by
    classical
    intro i
    exact isClosed_setOf_of_depends_on_finset {i.1.1, c i.1} (fun f => x (f i.1.1) = f (c i.1))
      (fun f g h hg => by
        simp only [h i.1.1 (by simp), h (c i.1) (by simp)]
        exact hg)
  obtain ⟨f, hf, hft⟩ := hFc.inter_iInter_nonempty t htc (fun T => by
    obtain ⟨u, hu, hT⟩ := hfin (T.map (Function.Embedding.subtype _))
    refine ⟨⇑u, pairCondition_of_wild hu, ?_⟩
    refine Set.mem_iInter₂.mpr fun i hi => ?_
    exact hT i.1 (Finset.mem_map_of_mem _ hi) i.2)
  obtain ⟨u, hu, hw⟩ := exists_isWildInertiaElement_of_allPairsCondition hal hf
  refine ⟨u, hw, fun i hi => ?_⟩
  have := Set.mem_iInter.mp hft ⟨i, hi⟩
  rw [hu]
  exact this

end G
end PadicSections
