import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.Sections
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.ContinuousProjections

namespace PadicSections
namespace G

open Filter Topology

theorem inverseLimitAugmentationValues_holds : InverseLimitAugmentationValues := by
  intro ι D P A _ _ _ _ _ _ _ _ _ π de cp L hG hπ hP hfl hbl n
  have := L.top
  constructor
  · rintro ⟨f, hfc, hfx, hfp, rfl⟩
    rw [AugmentationSubgroupClosure, finiteModuleLimit_mem_closure_iff L]
    intro a
    obtain ⟨b, h, hb'⟩ := hfl a
    have key := hb' (fun g => L.p b (f g)) ((finiteModuleLimit_continuous_proj L b).comp hfc)
      (fun g g' => by
        show L.p b (f (g * g')) = L.p b (f g) + π g • L.p b (f g')
        rw [hfx, map_add, L.p_smul])
      (fun i => by
        obtain ⟨m, hm⟩ := hfp i
        exact ⟨L.p b m, by
          show L.p b (f (cp i)) = π (cp i) • L.p b m - L.p b m
          rw [hm, map_sub, L.p_smul]⟩)
    rw [L.t_p] at key
    have hsub : AddSubgroup.closure {x : L.X a | ∃ g : D, ∃ m, x = g • m - m} ≤
        (AddSubgroup.closure {x : A | ∃ g : D, ∃ m : A, x = g • m - m}).map (L.p a) := by
      rw [AddSubgroup.closure_le]
      rintro x ⟨g, m, rfl⟩
      obtain ⟨m', rfl⟩ := finiteModuleLimit_proj_surjective L hG a m
      exact ⟨g • m' - m', AddSubgroup.subset_closure ⟨g, m', rfl⟩, by rw [map_sub, L.p_smul]⟩
    obtain ⟨s, hs, hs'⟩ := hsub key
    exact ⟨s, hs, hs'⟩
  · intro hn
    rw [AugmentationSubgroupClosure, finiteModuleLimit_mem_closure_iff L] at hn
    have hS : ∀ a b (h : a ≤ b) (f : P → L.X b),
        f ∈ {f : P → L.X b | Continuous f ∧ IsCrossedHomThrough π f ∧ (∀ i, IsPrincipalCrossedHomAt π f (cp i)) ∧
          f de = L.p b n} →
        (fun g => L.t a b h (f g)) ∈ {f : P → L.X a | Continuous f ∧ IsCrossedHomThrough π f ∧
          (∀ i, IsPrincipalCrossedHomAt π f (cp i)) ∧ f de = L.p a n} := by
      rintro a b h f ⟨h1, h2, h3, h4⟩
      refine ⟨(continuous_of_discreteTopology (f := fun x : L.X b => L.t a b h x)).comp h1,
        ?_, ?_, ?_⟩
      · intro g g'
        show L.t a b h (f (g * g')) = L.t a b h (f g) + π g • L.t a b h (f g')
        rw [h2, map_add, L.t_smul]
      · intro i
        obtain ⟨m, hm⟩ := h3 i
        exact ⟨L.t a b h m, by
          show L.t a b h (f (cp i)) = π (cp i) • L.t a b h m - L.t a b h m
          rw [hm, map_sub, L.t_smul]⟩
      · show L.t a b h (f de) = L.p a n
        rw [h4, L.t_p]
    have hne : ∀ a, ({f : P → L.X a | Continuous f ∧ IsCrossedHomThrough π f ∧
        (∀ i, IsPrincipalCrossedHomAt π f (cp i)) ∧ f de = L.p a n}).Nonempty := by
      intro a
      obtain ⟨b, h, hb'⟩ := hbl a
      obtain ⟨s, hs, hs'⟩ := hn b
      have hle : (AddSubgroup.closure {x : A | ∃ g : D, ∃ m : A, x = g • m - m}).map (L.p b) ≤
          AddSubgroup.closure {x : L.X b | ∃ g : D, ∃ m, x = g • m - m} := by
        rw [AddSubgroup.map_le_iff_le_comap, AddSubgroup.closure_le]
        rintro x ⟨g, m, rfl⟩
        show L.p b (g • m - m) ∈ AddSubgroup.closure {x : L.X b | ∃ g : D, ∃ m, x = g • m - m}
        rw [map_sub, L.p_smul]
        exact AddSubgroup.subset_closure ⟨g, L.p b m, rfl⟩
      have hmem : L.p b n ∈ AddSubgroup.closure {x : L.X b | ∃ g : D, ∃ m, x = g • m - m} := by
        rw [← hs']
        exact hle ⟨s, hs, rfl⟩
      obtain ⟨f, h1, h2, h3, h4⟩ := hb' _ hmem
      exact ⟨f, h1, h2, h3, by rw [h4, L.t_p]⟩
    obtain ⟨F, hFS, hFc⟩ := exists_section_finite_inverse_system (Y := fun a => P → L.X a)
      (fun a b h f => fun g => L.t a b h (f g))
      (fun a h f => funext fun g => hG.1 a h (f g))
      (fun a b c hab hbc f => funext fun g => hG.2 a b c hab hbc (f g))
      (fun a => {f : P → L.X a | Continuous f ∧ IsCrossedHomThrough π f ∧ (∀ i, IsPrincipalCrossedHomAt π f (cp i)) ∧
        f de = L.p a n}) hS
      (fun a => finite_continuous_crossedHom π hP _ (fun f hf => ⟨hf.1, hf.2.1⟩)) hne
    have hFc' : ∀ a b (h : a ≤ b) g, L.t a b h (F b g) = F a g :=
      fun a b h g => congrFun (hFc a b h) g
    have hlim : ∀ g, ∃ m : A, ∀ a, L.p a m = F a g :=
      fun g => L.lim (fun a => F a g) (fun a b h => hFc' a b h g)
    choose f hf using hlim
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · rw [continuous_def]
      intro U hU
      rw [isOpen_iff_mem_nhds]
      intro g0 hg0
      have hU' : U ∈ 𝓝 (f g0) := hU.mem_nhds hg0
      rw [← nhds_translation_add_neg (f g0)] at hU'
      obtain ⟨K, hK, hKU⟩ := Filter.mem_comap.mp hU'
      obtain ⟨a, -, ha⟩ := L.nhds0.mem_iff.mp hK
      have hV : F a ⁻¹' {F a g0} ∈ 𝓝 g0 :=
        (hFS a).1.continuousAt.preimage_mem_nhds ((isOpen_discrete _).mem_nhds rfl)
      refine Filter.mem_of_superset hV ?_
      intro g hg
      apply hKU
      apply ha
      show L.p a (f g + -f g0) = 0
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hg
      rw [map_add, map_neg, hf, hf, hg, add_neg_cancel]
    · intro g g'
      have h0 := L.sep (f (g * g') - (f g + π g • f g')) (fun a => by
        rw [map_sub, map_add, L.p_smul, hf, hf, hf, (hFS a).2.1]
        exact sub_self _)
      exact sub_eq_zero.mp h0
    · intro i
      obtain ⟨M, hMS, hMc⟩ := exists_section_finite_inverse_system (Y := fun a => L.X a)
        (fun a b h x => L.t a b h x) hG.1 hG.2
        (fun a => {m : L.X a | F a (cp i) = π (cp i) • m - m})
        (by
          intro a b h m hm
          show F a (cp i) = π (cp i) • L.t a b h m - L.t a b h m
          rw [← hFc' a b h, show F b (cp i) = π (cp i) • m - m from hm, map_sub, L.t_smul])
        (fun a => Set.toFinite _)
        (fun a => (hFS a).2.2.1 i)
      obtain ⟨m, hm⟩ := L.lim M hMc
      refine ⟨m, ?_⟩
      have h0 := L.sep (f (cp i) - (π (cp i) • m - m)) (fun a => by
        rw [map_sub, map_sub, L.p_smul, hf, hm, show F a (cp i) = π (cp i) • M a - M a from hMS a]
        exact sub_self _)
      exact sub_eq_zero.mp h0
    · have h0 := L.sep (f de - n) (fun a => by
        rw [map_sub, hf, (hFS a).2.2.2]
        exact sub_self _)
      exact sub_eq_zero.mp h0

end G
end PadicSections
