import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.WithoutConnectedness
import Gln.ArtinConjecture.GaloisFields.Combinatorics.OrderedSubdivision.LastFacet
import Gln.ArtinConjecture.GaloisFields.Topology.SimplicialFans.FlagsFaceToFace

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false

noncomputable section
namespace ArtinGaloisProofs.v6_ord
open Classical ArtinGalois.TFan ArtinGaloisProofs.FanCommonRefinement ArtinGaloisProofs.FanOrdering

theorem exists_good_faceToFace_subdivision (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ)
    (b0 : Module.Basis (Fin n) ℝ E) (Ω : Set E) (G : Type) [Group G] (act : G →* (E ≃L[ℝ] E))
    (𝒱 : Set (Set E)) (F : Set (List E)) (hΩ : OpenCone Ω) (hF0 : IsSimplicialFan Ω F) (hI : ArtinGalois.TFan.Inv act F)
    (hSub : FanSubordinate F 𝒱) : ∃ S : Set (Fin n → E), ArtinGalois.OrderedFanSubdivision.Good b0 Ω act 𝒱 S ∧ ArtinGalois.SmallRelativeCycleSubdivision.F2F S := by
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Set (Finset E), 𝒜 = List.toFinset '' F := ⟨_, rfl⟩
  have hF : SetFan Ω 𝒜 := h𝒜 ▸ setFan_of hF0
  refine ⟨{s | ∃ A ∈ 𝒜, ∃ u : Fin n → E, Enum A u ∧ s = psum u}, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro γ s ⟨A, hA, u, hu, rfl⟩
    have hA' : A.image (act γ) ∈ 𝒜 := by
      rw [h𝒜] at hA ⊢
      exact inv_image hI γ A hA
    refine ⟨A.image (act γ), hA', fun j => act γ (u j), enum_of_card ((act γ).injective.comp hu.inj)
      (fun j => Finset.mem_image_of_mem _ (hu.mem j))
      (by rw [Finset.card_image_of_injective _ (act γ).injective, hu.card]), ?_⟩
    funext i
    simp [psum, map_sum]
  · rintro s ⟨A, hA, u, hu, rfl⟩
    have hn : 0 < n := hu.card ▸ (hF.ne A hA).card_pos
    refine ⟨by rw [det_psum]; exact det_ne b0 (hu.li (hF.li A hA)) hn, fun i => ?_, ?_⟩
    · exact hF.pos_mem hΩ (hF.down A hA _ (Fs_sub hu i) (Fs_nonempty u i)) (pos_Fs u hu.inj i)
    · have hA0 := hA
      rw [h𝒜] at hA0
      obtain ⟨g, hg, rfl⟩ := hA0
      obtain ⟨V, hV, hsub⟩ := hSub g hg
      refine ⟨V, hV, fun i => hsub ⟨(coneOf_iff g (nodup_of_gens hF0 hg) _).2
        ((pos_Fs u hu.inj i).cl.mono (Fs_sub hu i)), ?_⟩⟩
      exact fun h0 => hF.pos_ne hΩ (hF.down _ hA _ (Fs_sub hu i) (Fs_nonempty u i)) (pos_Fs u hu.inj i) h0
  · intro y hy
    obtain ⟨A, hA, hcard, hcl, -⟩ := generic hF hΩ b0 hy isOpen_univ (by rw [closure_univ]; exact Set.mem_univ y)
    obtain ⟨u0, hu0⟩ := exists_enum hcard
    obtain ⟨c, hc, hyc⟩ := (hu0.cl_iff y).1 hcl
    obtain ⟨σ, hσ⟩ := exists_sort c
    refine ⟨psum (u0 ∘ σ), ⟨A, hA, u0 ∘ σ, hu0.comp σ, rfl⟩, ?_⟩
    rw [← hyc, ← Equiv.sum_comp σ (fun j => c j • u0 j)]
    exact mem_closure_openConeOfTuple (u0 ∘ σ) (c ∘ σ) hσ (fun j => hc _)
  · rintro s ⟨A, hA, u, hu, rfl⟩ s' ⟨A', hA', u', hu', rfl⟩ ⟨x, ⟨t, ht, hx⟩, ⟨t', ht', hx'⟩⟩
    rw [sum_psum] at hx hx'
    have hpA : Pos A x := (hu.pos_iff x).2 ⟨tl t, tl_pos_of_pos ht, hx.symm⟩
    have hpA' : Pos A' x := (hu'.pos_iff x).2 ⟨tl t', tl_pos_of_pos ht', hx'.symm⟩
    have hAA := hF.uniq hΩ hA hA' hpA hpA'
    subst hAA
    have hW : ∀ v ∈ A, Function.extend u (tl t) 0 v = Function.extend u' (tl t') 0 v := by
      have := hF.li A hA (fun v => Function.extend u (tl t) 0 v - Function.extend u' (tl t') 0 v) (by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [hu.sum (fun v => Function.extend u (tl t) 0 v • v),
          hu'.sum (fun v => Function.extend u' (tl t') 0 v • v)]
        simp only [hu.inj.extend_apply, hu'.inj.extend_apply]
        rw [← hx, ← hx', sub_self])
      exact fun v hv => sub_eq_zero.1 (this v hv)
    choose π hπ using fun j => hu.surj (u' j) (hu'.mem j)
    have hπi : Function.Injective π := fun a b e => hu'.inj (by rw [← hπ a, ← hπ b, e])
    have hcoef : ∀ j, tl t' j = tl t (π j) := by
      intro j
      have := hW (u' j) (hu'.mem j)
      rw [hu'.inj.extend_apply, ← hπ j, hu.inj.extend_apply] at this
      exact this.symm
    have hid := perm_eq_of_strictAnti (strictAnti_tl_of_pos ht) π (Finite.injective_iff_bijective.1 hπi) (by
      intro a b hab
      have := strictAnti_tl_of_pos ht' hab
      rw [hcoef, hcoef] at this
      exact this)
    have huu : u' = u := funext fun j => by simpa [hid] using (hπ j).symm
    rw [huu]
  · intro y hy
    obtain ⟨N, hN, hfin⟩ := hF.locfin y hy
    refine ⟨interior N, interior_mem_nhds.2 hN, ?_⟩
    refine (hfin.biUnion fun A _ => (Set.Finite.pi (t := fun _ : Fin n => (↑A : Set E))
      fun _ => A.finite_toSet).image psum).subset ?_
    rintro s ⟨⟨A, hA, u, hu, rfl⟩, hne⟩
    rw [closure_inter_open_nonempty_iff isOpen_interior] at hne
    obtain ⟨z, ⟨t, ht, hz⟩, hzN⟩ := hne
    rw [sum_psum] at hz
    have hpz : Pos A z := (hu.pos_iff z).2 ⟨tl t, tl_pos_of_pos ht, hz.symm⟩
    exact Set.mem_iUnion₂.2 ⟨A, ⟨hA, z, interior_subset hzN, hpz.cl⟩, u,
      Set.mem_univ_pi.2 fun j => hu.mem j, rfl⟩
  · intro e hm s hs k
    obtain ⟨A, hA, u, hu, rfl⟩ := hs
    have hKn := (Fin.cast e.symm k).isLt
    by_cases hlast : (Fin.cast e.symm k).val + 1 < n
    · obtain ⟨hsw, hdet, huniq⟩ := facet_inner hF hΩ b0 hA hu (p := Fin.cast e.symm k)
        (q := ⟨(Fin.cast e.symm k).val + 1, hlast⟩) rfl
      refine ⟨psum (u ∘ Equiv.swap (Fin.cast e.symm k) ⟨(Fin.cast e.symm k).val + 1, hlast⟩),
        ⟨A, hA, _, hu.comp _, rfl⟩, fun heq => ?_, ?_, hdet, ?_⟩
      · rw [heq] at hdet
        nlinarith [mul_self_nonneg (b0.det (psum u))]
      · exact (fc_eq_iff_eq_off_index e _ _ k).2 fun i hi => hsw i hi
      · rintro s'' ⟨A'', hA'', u'', hu'', rfl⟩ k'' hfc
        have hk := index_eq_of_fc_psum_eq hF hΩ e hA hA'' hu hu'' hfc
        rw [hk] at hfc
        rcases huniq A'' hA'' u'' hu'' ((fc_eq_iff_eq_off_index e _ _ k).1 hfc) with h1 | h1
        · exact Or.inl ⟨h1, hk⟩
        · exact Or.inr ⟨h1, hk⟩
    · obtain ⟨A', hA', u', hu', hpre, hdet, huniq⟩ := facet_last hF hΩ b0 hA hu (l := Fin.cast e.symm k)
        (pen := ⟨(Fin.cast e.symm k).val - 1, by omega⟩) (by omega)
        (by show (Fin.cast e.symm k).val - 1 + 1 = (Fin.cast e.symm k).val; omega)
      refine ⟨psum u', ⟨A', hA', u', hu', rfl⟩, fun heq => ?_, ?_, hdet, ?_⟩
      · rw [heq] at hdet
        nlinarith [mul_self_nonneg (b0.det (psum u))]
      · exact (fc_eq_iff_eq_off_index e _ _ k).2 fun i hi => hpre i hi
      · rintro s'' ⟨A'', hA'', u'', hu'', rfl⟩ k'' hfc
        have hk := index_eq_of_fc_psum_eq hF hΩ e hA hA'' hu hu'' hfc
        rw [hk] at hfc
        rcases huniq A'' hA'' u'' hu'' ((fc_eq_iff_eq_off_index e _ _ k).1 hfc) with h1 | h1
        · exact Or.inl ⟨h1, hk⟩
        · exact Or.inr ⟨h1, hk⟩
  · rintro s ⟨A, hA, u, hu, rfl⟩ s' ⟨A', hA', u', hu', rfl⟩ t t' ht ht' h
    exact ArtinGaloisProofs.v6_ord.f2f hF hΩ hA hA' hu hu' t t' ht ht' h

end ArtinGaloisProofs.v6_ord

theorem ArtinGalois.SmallRelativeCycleSubdivision.ordSub2_holds : ArtinGalois.SmallRelativeCycleSubdivision.OrdSub2 := by
  unfold ArtinGalois.SmallRelativeCycleSubdivision.OrdSub2
  intro E _ _ _ n b0 Ω G _ act 𝒱 F hΩ hF hI hSub
  exact ArtinGaloisProofs.v6_ord.exists_good_faceToFace_subdivision E n b0 Ω G act 𝒱 F hΩ hF hI hSub
