import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part14
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.X
open Polynomial Filter Topology

theorem pushImplication_holds : pushImplication := by
  intro ta c Z hc hZ Y _ i hi hr x y g hg
  obtain ⟨n, ft⟩ := ta.hThin _ _ hc
  have fat : T.IsLocallyNonseparatingDenseOpen (Set.range i) := by
    have := ft (fun z => ∏ a ∈ hZ.toFinset, (z.1 - a)) (fun z _ => Finset.analyticAt_fun_prod _ fun a _ =>
      analyticAt_fst.sub analyticAt_const) fun z _ => ?_
    · refine (?_ : {p : Subtype c | ∏ a ∈ hZ.toFinset, (p.1.1 - a) ≠ 0} = Set.range i) ▸ this
      rw [hr]; symm; ext z
      simp only [Set.mem_ofPred_eq, Finset.prod_ne_zero_iff, Set.Finite.mem_toFinset, sub_ne_zero]
      exact ⟨fun h a ha e => h (e ▸ ha), fun h k => h _ k rfl⟩
    · have ht : Tendsto (fun q : ℂ => (q, z.2)) (𝓝[≠] z.1) (𝓝 z) :=
        (Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left nhdsWithin_le_nhds
      refine ht.frequently (Eventually.frequently ?_)
      simp only [Finset.prod_ne_zero_iff, eventually_all_finset, sub_ne_zero]
      intro a _
      by_cases h : z.1 = a
      · exact h ▸ self_mem_nhdsWithin
      · exact eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds h)
  let e := hi.toHomeomorph
  let j : C(Set.range i, Y) := ⟨e.symm, e.symm.continuous⟩
  have ij : i.comp j = T.sv (Set.range i) :=
    ContinuousMap.ext fun w => congrArg Subtype.val (e.apply_symm_apply w)
  obtain ⟨q, hq, rfl⟩ := (ta.hFillOn _ _ (ta.hNiceOf _ n).1 fat (e x) (e y)).2 hg
  refine ⟨profinitePathMap j q, ?_, by rw [← profinitePathMap_comp, ij]⟩
  have := P.map j hq
  rwa [show j (e x) = x from e.symm_apply_apply x, show j (e y) = y from e.symm_apply_apply y] at this

end PadicSections.GrothendieckTeichmullerTheory.X
