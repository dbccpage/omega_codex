import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.LeafTransport.Data
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.EulerOperator

namespace AbsoluteGrothendieck.DiscClassDeformation.Tr
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.DiscClassDeformation.Top AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

theorem tr_count {α : Type} (S : Finset α) (a b : α → ℕ) (hle : ∀ x ∈ S, a x ≤ b x)
    (he : ∑ x ∈ S, a x = ∑ x ∈ S, b x) : ∀ x ∈ S, a x = b x := (Finset.sum_eq_sum_iff_of_le hle).1 he

theorem tr_sup {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] (d : V) (v n : ι → V) (S : Set ι)
    (hn : ∀ k, v k - n k ∈ Submodule.span K {d}) : Submodule.span K {d} ⊔ Submodule.span K (v '' S) =
      Submodule.span K (Set.range fun o : Option S => o.elim d fun k => n k) := by
  have hd : Submodule.span K {d} ≤ Submodule.span K (Set.range fun o : Option S => o.elim d fun k => n k) :=
    Submodule.span_mono (by rintro _ rfl; exact ⟨none, rfl⟩)
  refine le_antisymm (sup_le hd (Submodule.span_le.2 ?_)) (Submodule.span_le.2 ?_)
  · rintro _ ⟨k, hk, rfl⟩
    rw [← sub_add_cancel (v k) (n k)]
    exact Submodule.add_mem _ (hd (hn k)) (Submodule.subset_span ⟨some ⟨k, hk⟩, rfl⟩)
  · rintro _ ⟨_ | k, rfl⟩
    · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self d)
    · show n k ∈ _
      rw [← sub_sub_cancel (v k) (n k)]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span ⟨k, k.2, rfl⟩))
        (Submodule.mem_sup_left (hn k))

theorem leafTransportOfParts_holds (p : ℕ) [Fact p.Prime] : BTr p := by
  intro hB hTh CC CC' _ _ _ _ _ _ _ _ _ _ m m' h R f L L' r r' μ φ0 φ hS hS' hC hC' hr hφ hβ hX hc hE hH hT hd hρ
    q v γ hG
  classical
  obtain ⟨hh, U, hD⟩ := id hS
  obtain ⟨_, _, hD0⟩ := id hS'
  have H : tr_H L L' φ0 φ := ⟨hX, hD.w0, hD0.w0, hc, hE, hT, hd, hρ⟩
  have hD' := tr_StD H hH hD hS'
  obtain ⟨-, -, b0, bd, b01, brk, -, -, bT0, -, -, ⟨C, -, -, bC⟩, bn, -⟩ := hB CC m h R f L r hh U hD
  obtain ⟨-, -, b0', bd', -, brk', -, -, -, -, -, ⟨C', -, -, bC'⟩, bn', -⟩ := hB CC' m' h R f L' r' _ _ hD'
  have hr0 : ∀ i, 0 ≤ r i := fun i => (hD.rg.gen i).1.le
  have ex1 : ∀ k i, ∃ x', (nr L hh (v k) i, x') ∈ tr_G φ hX := fun k i => by
    obtain ⟨-, K, hK⟩ := hG.1 k
    have h1 := hK 0
    rw [pow_zero, connectionPolynomial_one] at h1
    obtain ⟨x', h2, -⟩ := exists_mem_graph_normLe φ hX hr hH (((bC _ _).1 h1).2 i)
    exact ⟨x', h2⟩
  choose v' hv' using ex1
  have hG' : Gens L' r' μ v' fun k => φ0 (γ k) := by
    refine ⟨fun k => ?_, fun ψ hψ => ?_⟩
    · obtain ⟨h1, K, hK⟩ := hG.1 k
      have h2 : nr L hh (v k) ∈ L.W1 := by simpa using L.W1.sub_mem h1 (b01 (bn (v k)).1)
      refine ⟨tr_W1 H (hv' k) h2, K, fun n i j => ?_⟩
      have h3 := Bd_add_W0 L hr0 (hK n) (L.W0.neg_mem (connectionPolynomial_mem_of_stable L L.W0 (fun ψ h => nabla_mem_of_theta_stable L _ bT0 h)
        ((Polynomial.X - Polynomial.C (γ k)) ^ n) (bn (v k)).1))
      rw [pol_sub_right, neg_sub, add_sub_cancel] at h3
      obtain ⟨_, -, h4⟩ := exists_mem_graph_normLe φ hX hr hH (h3 i j)
      exact h4 _ (minor_pair_mem_graph H (tr_pow H (hv' k) (γ k) n) i j)
    · have h1 : ∀ j, IsCocycleWithLocalizedMinors L r (pj L U (Pi.single j 1)) := fun j => by
        have h2 : ∀ i, NLe L.β r ((Pi.single j 1 : Fin R → LeafSeriesFractionField m CC) i) 1 := fun i => by
          by_cases hi : i = j
          · subst hi
            simpa using NLe_of_HLe (HLe_of_Le (additiveForm_apply_zero hD.rg.add) (gaussLe_one₂ r))
          · simpa [hi] using NLe_zero
        exact ⟨(bn _).2.1, _, ((bC _ _).2 ((bC _ _).2 h2).2).1⟩
      choose c hc1 hc2 using fun j => hG.2 _ (h1 j)
      have ex2 : ∀ j k, ∃ x', (c j k, x') ∈ tr_G φ hX ∧ MemLocalizationAwayS L'.β r' x' := fun j k => by
        obtain ⟨K, hK⟩ := hc1 j k
        obtain ⟨x', a1, a2⟩ := exists_mem_graph_normLe φ hX hr hH hK
        exact ⟨x', a1, K, a2 _ a1⟩
      choose c' a1 a2 using ex2
      have h3 : ∀ j, pj L' (fun k i => φ (U k i)) (Pi.single j 1) - ∑ k, c' j k • v' k ∈ L'.W0 := fun j => by
        have h4 : pj L U (Pi.single j 1) - ∑ k, c j k • nr L hh (v k) ∈ L.W0 := by
          have := L.W0.add_mem (hc2 j) (L.W0.sum_mem (t := Finset.univ) fun k _ => L.W0.smul_mem (c j k) (bn (v k)).1)
          simpa only [smul_sub, Finset.sum_sub_distrib, sub_add_sub_cancel] using this
        have h5 : vectorsRelatedByGraph H (pj L U (Pi.single j 1) - ∑ k, c j k • nr L hh (v k))
            (pj L' (fun k i => φ (U k i)) (Pi.single j 1) - ∑ k, c' j k • v' k) := fun i => by
          rw [Pi.sub_apply, Pi.sub_apply, Finset.sum_apply, Finset.sum_apply]
          exact tr_sub H (vectorsRelatedByGraph_projection H U (tr_single H j) i) (tr_sum H _ _ _ fun k _ => tr_mul H (a1 j k) (hv' k i))
        refine (b0' _).2 fun i l => tr_zero φ hX ?_
        rw [← (b0 _).1 h4 i l]
        exact minor_pair_mem_graph H h5 i l
      obtain ⟨h6, K, hK⟩ := hψ
      obtain ⟨n1, -, -, -⟩ := bn' ψ
      obtain ⟨-, -, n2, n3⟩ := bn' (nr L' (fun i => φ (hh i)) ψ)
      have b01' := (hB CC' m' h R f L' r' _ _ hD').2.2.2.2.1
      rw [n2 (by simpa using L'.W1.sub_mem h6 (b01' n1))] at n3
      have hr1 : ∀ i, 0 ≤ r' i := fun i => (hD'.rg.gen i).1.le
      refine ⟨fun k => ∑ j, nr L' (fun i => φ (hh i)) ψ j * c' j k, fun k => ?_, ?_⟩
      · refine Finset.sum_induction _ (MemLocalizationAwayS L'.β r') (fun a b ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, NLe_add hr1 ha hb⟩)
          ⟨0, NLe_zero⟩ fun j _ => ?_
        obtain ⟨K', hK'⟩ := a2 j k
        exact ⟨_, NLe_mul hr1 hD'.rg.add (((bC' _ _).1 hK).2 j) hK'⟩
      · have := L'.W0.add_mem n1 (L'.W0.sum_mem (t := Finset.univ) fun j _ =>
          L'.W0.smul_mem (nr L' (fun i => φ (hh i)) ψ j) (h3 j))
        simp only [smul_sub, Finset.sum_sub_distrib, ← n3, sub_add_sub_cancel, Finset.smul_sum, smul_smul] at this
        rw [Finset.sum_comm] at this
        simpa only [Finset.sum_smul] using this
  refine ⟨⟨v', hG'⟩, ?_⟩
  have th := (hTh CC m h R f L r μ hS hC).2 q v γ hG
  have th' := (hTh CC' m' h R f L' r' μ hS' hC').2 q v' _ hG'
  have hN : ∀ x y, Near (L'.β 0) μ (φ0 x) (φ0 y) ↔ Near (L.β 0) μ x y := fun x y => by
    simp only [Near, hβ, ← map_sub, hφ]
  have le : ∀ x, Module.finrank (LeafSeriesFractionField m' CC') (L'.GrowthClassSpan r' μ (φ0 x)) ≤ Module.finrank (LeafSeriesFractionField m CC) (L.GrowthClassSpan r μ x) := fun x => by
    have hs : {k | Near (L'.β 0) μ (φ0 x) (φ0 (γ k))} = {k | Near (L.β 0) μ x (γ k)} := Set.ext fun k => hN _ _
    rw [th.2.1, th'.2.1, hs, LeafModule₂.W0, LeafModule₂.W0, tr_sup _ v (fun k => nr L hh (v k)) _ fun k => (bn (v k)).1,
      tr_sup _ v' v' _ fun k => by simp]
    exact tr_span φ hX _ _ (by
      rintro (_ | k) i
      · exact tr_d H i
      · exact hv' k i)
  intro x
  have ha := hD.rg.add 0
  obtain ⟨S, -, s2, s3⟩ := exists_separated_subset_representatives (Near (L.β 0) μ) (near_refl_of_additive ha hC.1.le) (fun _ _ => near_symm_of_additive₂ ha)
    (insert x (Finset.univ.image γ))
  have cov : ∀ k, ∃ x0 ∈ S, Near (L.β 0) μ x0 (γ k) := fun k =>
    s3 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have e1 : L.W0 ⊔ ⨆ x ∈ S, L.GrowthClassSpan r μ x = L.W1 := by
    refine le_antisymm (sup_le b01 (iSup₂_le fun x _ => Submodule.span_le.2 fun _ h => h.1)) ?_
    rw [th.2.2.1]
    refine sup_le_sup_left (Submodule.span_le.2 ?_) _
    rintro _ ⟨k, rfl⟩
    obtain ⟨x0, a1, a2⟩ := cov k
    exact (le_iSup₂ (f := fun x (_ : x ∈ S) => L.GrowthClassSpan r μ x) x0 a1)
      (by rw [Wc_eq_of_near hTh hS hC hG a2]; exact generator_mem_classSpace hG k)
  have e2 : L'.W0 ⊔ ⨆ x ∈ S.image φ0, L'.GrowthClassSpan r' μ x = L'.W1 := by
    refine le_antisymm (sup_le (hB CC' m' h R f L' r' _ _ hD').2.2.2.2.1
      (iSup₂_le fun x _ => Submodule.span_le.2 fun _ h => h.1)) ?_
    rw [th'.2.2.1]
    refine sup_le_sup_left (Submodule.span_le.2 ?_) _
    rintro _ ⟨k, rfl⟩
    obtain ⟨x0, a1, a2⟩ := cov k
    exact (le_iSup₂ (f := fun x (_ : x ∈ S.image φ0) => L'.GrowthClassSpan r' μ x) _ (Finset.mem_image_of_mem _ a1))
      (by rw [Wc_eq_of_near hTh hS' hC' hG' ((hN _ _).2 a2)]; exact generator_mem_classSpace hG' k)
  have f1 := (th.2.2.2.2 S s2).2
  have f2 := (th'.2.2.2.2 (S.image φ0) (by
    simp only [Finset.forall_mem_image, hN]
    exact fun x hx y hy hn => congrArg φ0 (s2 x hx y hy hn))).2
  rw [e1] at f1
  rw [e2, Finset.sum_image fun _ _ _ _ h => φ0.injective h] at f2
  obtain ⟨x0, a1, a2⟩ := s3 x (Finset.mem_insert_self _ _)
  have f3 := tr_count S (fun x => Module.finrank (LeafSeriesFractionField m' CC') (L'.GrowthClassSpan r' μ (φ0 x)) - 1)
    (fun x => Module.finrank (LeafSeriesFractionField m CC) (L.GrowthClassSpan r μ x) - 1) (fun x _ => Nat.sub_le_sub_right (le x) 1) (by omega) x0 a1
  have g1 : Module.finrank (LeafSeriesFractionField m CC) L.W0 = 1 := finrank_span_singleton bd
  have g2 : Module.finrank (LeafSeriesFractionField m' CC') L'.W0 = 1 := finrank_span_singleton bd'
  have g3 := Submodule.finrank_mono (baseSpace_le_classSpace hTh hS hC hG x0)
  have g4 := Submodule.finrank_mono (baseSpace_le_classSpace hTh hS' hC' hG' (φ0 x0))
  rw [← Wc_eq_of_near hTh hS hC hG a2, ← Wc_eq_of_near hTh hS' hC' hG' ((hN _ _).2 a2)]
  omega

end
end AbsoluteGrothendieck.DiscClassDeformation.Tr
