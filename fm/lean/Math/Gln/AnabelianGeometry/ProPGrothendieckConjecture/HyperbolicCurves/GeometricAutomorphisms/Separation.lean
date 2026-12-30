import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.LinearMapsModInner

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves

theorem x2_sep {G : Type} [Group G] (I C : Subgroup G)
    (h : ∀ g ∉ I, ∃ U : Subgroup G, U.Normal ∧ U.FiniteIndex ∧ I ≤ U ∧ g ∉ U) (hC : I.relIndex C ≠ 0) :
    ∃ U : Subgroup G, U.Normal ∧ U.FiniteIndex ∧ U ⊓ C ≤ I := by
  have h' : ∀ g : G, ∃ U : Subgroup G, U.Normal ∧ U.FiniteIndex ∧ I ≤ U ∧ (g ∈ U → g ∈ I) := by
    intro g
    by_cases hg : g ∈ I
    · exact ⟨⊤, inferInstance, inferInstance, le_top, fun _ => hg⟩
    · obtain ⟨U, a, b, c, d⟩ := h g hg
      exact ⟨U, a, b, c, fun x => absurd x d⟩
  choose U hn hf hI hU using h'
  haveI : (I.subgroupOf C).FiniteIndex := ⟨hC⟩
  refine ⟨⨅ q : C ⧸ I.subgroupOf C, U (q.out : C), ?_, ?_, ?_⟩
  · exact Subgroup.normal_iInf_normal fun q => hn _
  · exact Subgroup.finiteIndex_iInf fun q => hf _
  · rintro g ⟨hg, hgC⟩
    obtain ⟨i, hi⟩ := QuotientGroup.mk_out_eq_mul (I.subgroupOf C) (⟨g, hgC⟩ : C)
    have hg' := (Subgroup.mem_iInf.1 hg) (QuotientGroup.mk (⟨g, hgC⟩ : C))
    have hiI : ((i : C) : G) ∈ I := i.2
    rw [hi] at hg'
    have h1 : g * ((i : C) : G) ∈ I := hU _ (mul_mem hg' (hI _ hiI))
    exact (I.mul_mem_cancel_right hiI).1 h1

theorem x2_inf {G : Type} [Group G] (I A U : Subgroup G) [U.FiniteIndex] (hA : I.relIndex A = 0) :
    I.relIndex (U ⊓ A) = 0 := by
  by_contra h
  have h1 : (U ⊓ A).relIndex A ≠ 0 := by
    rw [Subgroup.inf_relIndex_right]
    exact Subgroup.FiniteIndex.index_ne_zero (H := U.subgroupOf A)
  exact Subgroup.relIndex_ne_zero_trans h h1 hA

theorem x2_holds : X2 := by
  intro G _ I _ hI hsep hc
  have key : ∀ A B : Subgroup G, A.Normal → B.Normal → I.relIndex A = 0 → I.relIndex B = 0 → I.relIndex ⁅A, B⁆ = 0 := by
    intro A B hA hB a b
    by_contra h
    obtain ⟨U, hn, hf, hU⟩ := x2_sep I _ hsep h
    refine hc (U ⊓ A) B inferInstance hB (le_trans (le_inf ?_ ?_) hU) (x2_inf I A U a) b
    · exact le_trans (Subgroup.commutator_le_left _ _) inf_le_left
    · exact Subgroup.commutator_mono inf_le_right le_rfl
  refine ⟨hI, fun A B hA hB => ⟨key A B hA hB, fun hs => ?_⟩⟩
  have hd : ∀ n, I.relIndex (derivedSeries G n) = 0 := by
    intro n
    induction n with
    | zero => rw [derivedSeries_zero, Subgroup.relIndex_top_right]; exact hI
    | succ n ih => rw [derivedSeries_succ]; exact key _ _ (derivedSeries_normal G n) (derivedSeries_normal G n) ih ih
  obtain ⟨n, hn⟩ := hs.solvable
  have hle : derivedSeries G n ≤ A := by
    have := map_derivedSeries_le_derivedSeries (QuotientGroup.mk' A) n
    rw [hn, le_bot_iff, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at this
    exact this
  exact Subgroup.relIndex_eq_zero_of_le_right hle (hd n)

end ProPGrothendieck.HyperbolicCurves
