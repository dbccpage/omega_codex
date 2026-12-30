import Gln.Functoriality.TensorProducts.SphericalComponent.AverageProjection
open Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac InducedModule.IsotypicModuleQuotient CompactSubgroupAverage AutomorphicRepComparison.ScalarSubquotient
namespace AveragedMaximalSubmodule
variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup X] [Module ℂ X]
  {τ : Representation ℂ G X} {O : Set (X → X)} {I : Submodule ℂ X} {J : Subgroup G}
def TranslatesAverageInto (τ : Representation ℂ G X) (hJ : IsCompact (J : Set G)) (V N : Submodule ℂ X) : Submodule ℂ X :=
  V ⊓ ⨅ g, N.comap (av τ hJ ∘ₗ τ g)
theorem mem_translatesAverageInto {hJ : IsCompact (J : Set G)} {V N : Submodule ℂ X} {φ : X} :
    φ ∈ TranslatesAverageInto τ hJ V N ↔ φ ∈ V ∧ ∀ g, av τ hJ (τ g φ) ∈ N := by
  simp [TranslatesAverageInto, Submodule.mem_iInf]
theorem Ud_le_left {hJ : IsCompact (J : Set G)} {V N : Submodule ℂ X} : TranslatesAverageInto τ hJ V N ≤ V := inf_le_left
theorem stable_union_range_iff {U : Submodule ℂ X} :
    Stab (O ∪ Set.range fun g x => τ g x) U ↔ Stab O U ∧ ∀ g, ∀ φ ∈ U, τ g φ ∈ U :=
  ⟨fun h => ⟨fun φ hφ A hA => h φ hφ A (.inl hA), fun g φ hφ => h φ hφ _ (.inr ⟨g, rfl⟩)⟩,
    fun h φ hφ A hA => hA.elim (h.1 φ hφ A) fun ⟨g, e⟩ => by subst e; exact h.2 g φ hφ⟩
variable (hI : I ≤ SmV τ) (hIi : Inv τ I) (hO : Stab O I) (hLi : Line O I)
  (hc : ∀ A ∈ O, ∀ g, ∀ φ ∈ I, A (τ g φ) = τ g (A φ))
include hI hIi hO hLi hc
theorem av_comm_of_mem_operators (hJ : IsCompact (J : Set G)) {A} (hA : A ∈ O) {φ} (hφ : φ ∈ I) : av τ hJ (A φ) = A (av τ hJ φ) :=
  (map_compactAverage_of_equivariant hJ (A := I) (D := A) ⟨(hLi A hA).1, fun c a _ => (hLi A hA).2 c a⟩ (fun c _ a ha => hIi c a ha) hI
    (fun a ha => hI (hO a ha A hA)) (fun c _ a ha => hc A hA c a ha) hφ).symm
theorem stab_Ud (hJ : IsCompact (J : Set G)) {V N : Submodule ℂ X} (hV : Stab (O ∪ Set.range fun g x => τ g x) V)
    (hVI : V ≤ I) (hN : Stab O N) : Stab (O ∪ Set.range fun g x => τ g x) (TranslatesAverageInto τ hJ V N) := by
  refine stable_union_range_iff.2 ⟨fun φ hφ A hA => ?_, fun g φ hφ => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_translatesAverageInto.1 hφ
    refine mem_translatesAverageInto.2 ⟨(stable_union_range_iff.1 hV).1 φ h1 A hA, fun g => ?_⟩
    rw [← hc A hA g φ (hVI h1), av_comm_of_mem_operators hI hIi hO hLi hc hJ hA (hIi g φ (hVI h1))]
    exact hN _ (h2 g) A hA
  · obtain ⟨h1, h2⟩ := mem_translatesAverageInto.1 hφ
    refine mem_translatesAverageInto.2 ⟨(stable_union_range_iff.1 hV).2 g φ h1, fun g' => ?_⟩
    show av τ hJ (τ g' (τ g φ)) ∈ N
    rw [show τ g' (τ g φ) = τ (g' * g) φ by rw [map_mul, Module.End.mul_apply]]; exact h2 _
omit hO hLi hc in
theorem le_translatesAverageInto (hJ : IsCompact (J : Set G)) {V₀ V N : Submodule ℂ X} (hV0 : Stab (O ∪ Set.range fun g x => τ g x) V₀)
    (hV0I : V₀ ≤ I) (hle : V₀ ≤ V) (hN : V₀ ⊓ fx τ J ≤ N) : V₀ ≤ TranslatesAverageInto τ hJ V N := fun φ hφ =>
  mem_translatesAverageInto.2 ⟨hle hφ, fun g => hN ⟨compactAverage_mem (A := V₀) hJ (hI (hV0I ((stable_union_range_iff.1 hV0).2 g φ hφ)))
    (fun c _ => (stable_union_range_iff.1 hV0).2 c _ ((stable_union_range_iff.1 hV0).2 g φ hφ)), fun l hl => apply_av_of_mem hJ _ hl⟩⟩
omit hI hIi hO hLi hc
theorem zorn_rel {N₀ M : Submodule ℂ X} (sN : Stab O N₀) (sM : Stab O M) (hle : N₀ ≤ M) (S : Finset X)
    (hSM : ∀ y ∈ S, y ∈ M) (hne : N₀ ≠ M) (gen : ∀ U, Stab O U → N₀ ≤ U → U ≤ M → (∀ y ∈ S, y ∈ U) → U = M) :
    ∃ N, N₀ ≤ N ∧ IsIrreducibleSubquotient O N M := by
  classical
  have ch : ∀ c ⊆ {U : Submodule ℂ X | Stab O U ∧ N₀ ≤ U ∧ U ≤ M ∧ U ≠ M}, IsChain (· ≤ ·) c → ∀ y ∈ c,
      ∃ ub ∈ {U : Submodule ℂ X | Stab O U ∧ N₀ ≤ U ∧ U ≤ M ∧ U ≠ M}, ∀ z ∈ c, z ≤ ub := by
    intro c hc hch y hy
    have hd : DirectedOn (· ≤ ·) c := hch.directedOn
    refine ⟨sSup c, ⟨fun φ hφ A hA => ?_, (hc hy).2.1.trans (le_sSup hy), sSup_le fun U hU => (hc hU).2.2.1,
      fun e => ?_⟩, fun z hz => le_sSup hz⟩
    · obtain ⟨U, hU, hφU⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hd).1 hφ
      exact le_sSup hU ((hc hU).1 φ hφU A hA)
    · have : ∀ s : Finset X, (∀ z ∈ s, z ∈ M) → ∃ U ∈ c, ∀ z ∈ s, z ∈ U := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact fun _ => ⟨y, hy, by simp⟩
        | insert x s _ ih =>
          intro hs
          obtain ⟨U, hU, h1⟩ := ih fun z hz => hs z (Finset.mem_insert_of_mem hz)
          have hx : x ∈ sSup c := by rw [e]; exact hs x (Finset.mem_insert_self x s)
          obtain ⟨U', hU', h2⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hd).1 hx
          obtain ⟨W, hW, h3, h4⟩ := hd U hU U' hU'
          exact ⟨W, hW, fun z hz => by
            rcases Finset.mem_insert.1 hz with rfl | hz
            exacts [h4 h2, h3 (h1 z hz)]⟩
      obtain ⟨U, hU, h1⟩ := this S hSM
      exact (hc hU).2.2.2 (gen U (hc hU).1 (hc hU).2.1 (hc hU).2.2.1 h1)
  obtain ⟨N, hN0, hmax⟩ := zorn_le_nonempty₀ {U : Submodule ℂ X | Stab O U ∧ N₀ ≤ U ∧ U ≤ M ∧ U ≠ M} ch N₀
    ⟨sN, le_rfl, hle, hne⟩
  refine ⟨N, hN0, hmax.1.1, sM, lt_of_le_of_ne hmax.1.2.2.1 hmax.1.2.2.2, fun U hU h1 h2 => ?_⟩
  by_cases e : U = M
  · exact .inr e
  · exact .inl (le_antisymm (hmax.2 ⟨hU, hN0.trans h1, h2, e⟩ h1) h1)
end AveragedMaximalSubmodule
end FontaineMazurTheory
