import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.RiemannHurwitz.PlacesOverCusps

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality

theorem openSubgroup_riemannHurwitz_of_place_orbits (hOrb : Orb_Cut) : Sub_Cut := by
  intro k _ _ _ F _ _ _ _ _ _ g n x N U F1 _ _ _ _ _ _ q n1 y cb tb KK _ _ ac hGT malnormal_quotientKernel hU hqc hq hNq hL hI
  classical
  obtain ⟨hlin, hker, ⟨M, _, _, _, _, _, j, hfix, hgen⟩, O, hP⟩ := hGT
  have hNk : N = ac.ker := Subgroup.ext fun f => by rw [MonoidHom.mem_ker, hker]
  haveI hN : N.Normal := by rw [hNk]; infer_instance
  have hNU : N ≤ U := hNq ▸ quotientKernel_le
  haveI : (QuotientKernel q).Normal := by rw [hNq]; exact hN
  have hN1 : ∀ u : U, q u = 1 → ac u = 1 := fun u hu => (hker u).2 (hNq ▸ (coe_mem_quotientKernel_iff u).2 hu)
  have hN' : ∀ f : F, ac f = 1 → ∃ v : U, q v = 1 ∧ (v : F) = f := fun f h => by
    have h1 : f ∈ QuotientKernel q := hNq ▸ (hker f).1 h
    obtain ⟨v, hv, e⟩ := Subgroup.mem_map.1 h1
    exact ⟨v, MonoidHom.mem_ker.1 hv, e⟩
  choose bp hbp using (hOrb k M F KK ac j hlin hfix).2.1
  let S : Finset (Place k M) := Finset.univ.image fun c => bp (O c)
  have hSb : ∀ V, V ∈ S ↔ ∃ c, bp (O c) = V := fun V => by simp [S]
  have hinjS := cusp_places_injective hOrb hlin hfix hP malnormal_quotientKernel (fun c => bp (O c)) (fun c => hbp (O c))
  have hcardS : S.card = n := by
    rw [Finset.card_image_of_injective _ hinjS, Finset.card_univ, Fintype.card_fin]
  obtain ⟨B, _, _, _, _, _, j', i, S', hfix', hji, hS', hrh⟩ := riemannHurwitzOpenSubgroup_of_place_orbits hOrb k M F KK ac j U N S hlin hfix hU hN
    hNU (fun f hf => (hker f).1 hf) (mem_of_fixes_place_outside_branch_points hOrb hlin hfix hP (fun c => bp (O c)) (fun c => hbp (O c)) S hSb)
  have hcardS' : S'.card = n1 := card_places_over_cusps_eq hOrb hlin hfix hP malnormal_quotientKernel hN U hNU hU (fun c => bp (O c))
    (fun c => hbp (O c)) S hSb j' i hfix' hji S' hS' hL
  haveI : CompactSpace U := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen U hU).isCompact
  let af := descendedQuotientAction ac hq hN1
  have hfaith : ∀ f1 : F1, af f1 = 1 ↔ f1 ∈ (⊥ : Subgroup F1) := fun f1 =>
    ⟨fun h => Subgroup.mem_bot.2 (eq_one_of_quotientAction_eq_one ac hq hN1 hN' f1 h), fun h => by rw [Subgroup.mem_bot.1 h, map_one]⟩
  have hP1 : ∀ (b : Fin n1) (f1 : F1), MapsPlaceTo af f1 (translatePlace hlin.1 (tb b) (O (cb b))) (translatePlace hlin.1 (tb b) (O (cb b))) ↔
      f1 ∈ Cyc (y b) ⊔ ⊥ := fun b f1 => by
    rw [sup_bot_eq]
    have e1 : MapsPlaceTo af f1 (translatePlace hlin.1 (tb b) (O (cb b))) (translatePlace hlin.1 (tb b) (O (cb b))) ↔
        MapsPlaceTo ac ((Function.surjInv hq f1 : U) : F) (translatePlace hlin.1 (tb b) (O (cb b))) (translatePlace hlin.1 (tb b) (O (cb b))) :=
      Iff.rfl
    refine e1.trans ((fixes_translatePlace_iff_conj_fixes hlin.1 _ _ _).trans ((hP.1 _ _).trans
      ((mem_procyclic_conj_sup_iff N (tb b) (x (cb b)) _).symm.trans ?_)))
    rw [← hNq, ← map_mem_procyclic_image_iff hU hqc hI, Function.surjInv_eq hq]
  have hP2 : ∀ O' : Place k KK, (∃ (b : Fin n1) (f1 : F1), MapsPlaceTo af f1 (translatePlace hlin.1 (tb b) (O (cb b))) O') ∨
      ∀ f1 : F1, MapsPlaceTo af f1 O' O' → f1 ∈ (⊥ : Subgroup F1) := by
    intro O'
    rcases hP.2 O' with ⟨c, f, hf⟩ | h
    · left
      obtain ⟨b, ⟨hb, u, hu, z, hz, hfe⟩, -⟩ := hL c f
      subst hb
      have h2 := movesPlace_mul (movesPlace_mul (movesPlace_inv (movesPlace_translatePlace hlin.1 (tb b) (O (cb b))))
        (movesPlace_inv (fixes_cuspPlace_of_mem_procyclic hP _ hz))) hf
      have e : f * (z⁻¹ * (tb b)⁻¹) = u := by rw [hfe]; group
      rw [e] at h2
      refine ⟨b, q ⟨u, hu⟩, fun w => ?_⟩
      rw [show af (q ⟨u, hu⟩) = ac u from quotientAction_apply_quotient ac hq hN1 ⟨u, hu⟩]
      exact h2 w
    · right
      intro f1 hf1
      have h3 := h ((Function.surjInv hq f1 : U) : F) hf1
      rw [← hNq] at h3
      have h4 := (coe_mem_quotientKernel_iff _).1 h3
      rw [Function.surjInv_eq hq] at h4
      exact Subgroup.mem_bot.2 h4
  refine ⟨af, FunctionFieldAdelesRiemannRoch.gen k B, fun u => (quotientAction_apply_quotient ac hq hN1 u).symm,
    ⟨lin_quotientAction ac hq hN1 hqc hlin, hfaith, ⟨B, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, j', fix_quotientAction ac hq hN1 hfix', rfl⟩, fun b => translatePlace hlin.1 (tb b) (O (cb b)), hP1, hP2⟩, ?_⟩
  rw [← hgen, ← hcardS', ← hcardS]
  exact hrh

end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂
