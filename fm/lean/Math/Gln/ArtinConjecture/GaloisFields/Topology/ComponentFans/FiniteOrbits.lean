import Gln.ArtinConjecture.GaloisFields.Topology.ComponentFans.LocallyFiniteFan
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OrderedFanOfComponentFan
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation ArtinGalois.NeighbourhoodTriangulation ArtinGalois.LoewnerFineOrderedFan

theorem oFan_of_L (h : OFanLEx) : OFanEx := by
  intro htc K _ _ N X o hS c' hc' ε hε
  obtain ⟨T, h1, h2, h3, h4, h5, h6, h7⟩ := h K N X o hS c' hc' ε hε
  obtain ⟨C, A, hC, hCc, hCA⟩ := htc K N X hS c' hc'
  have hfin : ∀ a : FiniteAdelicGeneralLinear₂ K N, {σ | σ ∈ T ∧ (closure (X.openSimplexCone σ) ∩ C).Nonempty ∧
      (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = X.tag σ}.Finite := by
    intro a
    have hV : ∀ x ∈ C, ∃ V ∈ nhds x, {σ | σ ∈ T ∧ (closure (X.openSimplexCone σ) ∩ V).Nonempty ∧
        (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = X.tag σ}.Finite :=
      fun x hx => h6 (x, QuotientGroup.mk a) (hCc hx)
    choose V hVn hVf using hV
    obtain ⟨t, ht⟩ := hC.elim_nhds_subcover' V hVn
    refine (t.finite_toSet.biUnion fun x _ => hVf x.1 x.2).subset ?_
    rintro σ ⟨hσT, ⟨y, hy1, hy2⟩, hσa⟩
    have hy3 := ht hy2
    simp only [Set.mem_iUnion] at hy3
    obtain ⟨x, hxt, hyx⟩ := hy3
    simp only [Set.mem_iUnion]
    exact ⟨x, hxt, hσT, ⟨y, hy1, hyx⟩, hσa⟩
  have hfinA : (⋃ a ∈ (A : Set (FiniteAdelicGeneralLinear₂ K N)), {σ | σ ∈ T ∧ (closure (X.openSimplexCone σ) ∩ C).Nonempty ∧
      (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = X.tag σ}).Finite :=
    A.finite_toSet.biUnion fun a _ => hfin a
  refine ⟨T, h1, h2, h3, h4, h5, ?_, h7, ?_⟩
  · intro z hz
    obtain ⟨V, hV, hf⟩ := h6 z hz
    exact hf.subset fun σ ⟨hσ, hzσ, hzt⟩ => ⟨hσ, ⟨z.1, hzσ, mem_of_mem_nhds hV⟩, hzt⟩
  · refine ⟨hfinA.toFinset, ?_, ?_⟩
    · intro σ hσ
      rw [Set.Finite.coe_toFinset] at hσ
      simp only [Set.mem_iUnion] at hσ
      obtain ⟨a, -, hσ', -⟩ := hσ
      exact hσ'
    · intro σ hσT hmeet
      obtain ⟨t, ht0, i, hti, hns⟩ := hmeet
      obtain ⟨hcone, hcomp, -⟩ := h2 σ hσT
      have hyc : ∑ j, t j • (σ j).1 ∈ X.cone := nonneg_mem_cone X (fun j => (σ j).1) hcone t ht0 i hti
      obtain ⟨r, hr, hm1⟩ := exists_pos_smul_normalised_eq_one X hyc (σ i).2
      have hns' : ¬ X.Short c' (r • ∑ j, t j • (σ j).1, (σ i).2) := by
        rwa [short_smul_iff X hyc (σ i).2 hr]
      obtain ⟨g, x, hxC, a, haA, hg⟩ := hCA (r • ∑ j, t j • (σ j).1, (σ i).2) (cone_smul X hyc hr)
        (by rw [hm1]) (by rw [hm1]; linarith [Real.add_one_le_exp 1]) hns'
      have hg1 : X.act g (r • ∑ j, t j • (σ j).1) = x := congrArg Prod.fst hg
      have hg2 : iK K N g • (σ i).2 = QuotientGroup.mk a := congrArg Prod.snd hg
      have hx : x = ∑ j, (r * t j) • (tr X g σ j).1 := by
        rw [← hg1, ← ArtinGaloisProofs.CapProductCycle.hermitianActionLinear_apply, Finset.smul_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, map_smul]
        rfl
      have hd : 0 < Fintype.card X.ι := i.pos
      have htag : (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = X.tag (tr X g σ) := by
        rw [← hg2]
        simp only [Setup.tag, hd, dif_pos, tr, Setup.vertexAction₂]
        rw [hcomp ⟨0, hd⟩ i]
      have hmem : tr X g σ ∈ hfinA.toFinset := by
        rw [Set.Finite.mem_toFinset]
        simp only [Set.mem_iUnion]
        refine ⟨a, Finset.mem_coe.2 haA, h1 g σ hσT, ⟨x, ?_, hxC⟩, htag⟩
        rw [hx]
        exact mem_closure_openSimplexCone X _ _ fun j => mul_nonneg hr.le (ht0 j)
      exact ⟨g⁻¹, tr X g σ, hmem, (ArtinGaloisProofs.z4comb.tr_inv_tr X g σ).symm⟩

end ArtinGaloisProofs.OrderedFanOfComponentFan
