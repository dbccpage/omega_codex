import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.EmbeddingProblems.MinimalSubgroupKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.IntermediateStatements

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions

theorem min_section (p : ℕ) {E T : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] [Group T]
    [TopologicalSpace T] [T2Space T] (π : E →* T) (hc : Continuous π)
    (hs : Function.Surjective π)
    (hP : ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → N.Normal → ∃ n : ℕ, N.index = p ^ n)
    (hL : ∀ (P' P : Type) [Group P'] [Group P] [Finite P'] (q : P' →* P), Function.Surjective q →
      IsPGroup p q.ker → ∀ φ : T →* P, IsLocallyConstant φ →
      ∃ φ' : T →* P', IsLocallyConstant φ' ∧ ∀ h, q (φ' h) = φ h) :
    ∃ s : T →* E, Continuous s ∧ ∀ σ, π (s σ) = σ := by
  obtain ⟨S, hS⟩ := exists_minimal_closedSurjectingSubgroups π hc hs
  have hScl : IsClosed (S : Set E) := hS.prop.1
  have : CompactSpace S := isCompact_iff_compactSpace.mp hScl.isCompact
  let πS : S →* T := π.comp S.subtype
  have hπSc : Continuous πS := hc.comp continuous_subtype_val
  have hπSs : Function.Surjective πS := fun σ => by
    obtain ⟨e, he, h⟩ := hS.prop.2 σ
    exact ⟨⟨e, he⟩, h⟩
  have hinj : Function.Injective πS := by
    rw [injective_iff_map_eq_one]
    intro x hx
    by_contra hne
    have hne' : (x : E) ≠ 1 := fun h => hne (Subtype.ext h)
    obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := (x : E))) (Set.mem_compl_singleton_iff.mpr hne'.symm)
    have := ker_mem_open_normal_of_minimal p π hc hP hL S hS W.toSubgroup W.isOpen' (x : E) x.2 hx
    exact hW this rfl
  let e : S ≃* T := MulEquiv.ofBijective πS ⟨hinj, hπSs⟩
  have hec : Continuous e.toEquiv := hπSc
  have hes : Continuous e.toEquiv.symm := hec.continuous_symm_of_equiv_compact_to_t2
  refine ⟨S.subtype.comp e.symm.toMonoidHom, continuous_subtype_val.comp hes, fun σ => ?_⟩
  exact e.apply_symm_apply σ

variable (p : ℕ) [Fact p.Prime]

theorem continuous_section_of_minimal_closed_subgroup : MinimalOrMinorStatement p := by
  intro hL H0 E _ _ _ _ _ _ π hH0 hc hs hP
  exact min_section p π hc hs hP fun P' P _ _ _ q hq hk => hL H0 P' P q hH0 hq hk

end AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
