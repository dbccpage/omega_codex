import Gln.ArtinConjecture.GaloisFields.Families.RamificationAndTwists.MovingPrimes
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R Filter
open scoped Classical
noncomputable section
open ArtinGalois.ReciprocityTheoremAssembly ArtinGaloisProofs.DecompositionInertiaTransport

theorem ArtinGaloisProofs.rk5_d.inertiaFixesSplitExtension_holds : ArtinGaloisProofs.rk5_d.InertiaFixesSplitExtension := by
  unfold ArtinGaloisProofs.rk5_d.InertiaFixesSplitExtension
  intro B D D' A A' f Y hY w hw P hP g hg
  obtain ⟨hI, hF⟩ := Subgroup.mem_inf.1 hg
  refine hY P ⟨hP.1, ArtinGaloisProofs.rk5_h.p_mem hP hw⟩ (Subgroup.mem_inf.2 ⟨?_, hF⟩)
  have h := QPlace.I_le_D ⟨P, hP.1⟩ hI
  rw [QPlace.D_eq] at h
  exact h

theorem ArtinGaloisProofs.rk5_d.forallRamifiedSetFiniteDisjoint_holds : ArtinGaloisProofs.rk5_d.ForallRamifiedSetFiniteDisjoint := by
  unfold ArtinGaloisProofs.rk5_d.ForallRamifiedSetFiniteDisjoint ArtinGaloisProofs.rk5_d.RamifiedSetFiniteDisjoint
  intro _ _fin _sin B Δ D₀ 𝓦 hW i' i h n C τ hP Y hYL hY
  have hfin := ram_finite (D := hW.D i) (hW.fits i')
  refine ⟨(hW.D i).S0 ∪ hfin.toFinset, Finset.subset_union_left, fun a m hm => ?_, fun v => ?_⟩
  · rcases Finset.mem_union.1 hm with hm | hm
    · exact (hW.D i).qS a m hm
    · obtain ⟨P, hPq, hn⟩ := hfin.mem_toFinset.1 hm
      exact hW.not_split_in_extension i a m P hPq (decomposition_inf_gal_le_gal_of_split (v := ⟨P, hPq.1⟩) (hW.fits i)
        (hP.2.2.1 _ (not_unr (hW.fits i) (hW.fits i') C hP.1 hn)))
  · rw [Finset.mem_union, hfin.mem_toFinset]
    rfl

theorem ArtinGaloisProofs.rk5_d.n_ReadLev_holds : ArtinGaloisProofs.rk5_d.N_ReadLev := by
  unfold ArtinGaloisProofs.rk5_d.N_ReadLev ArtinGaloisProofs.rk5_d.ReadLev
  intro _ _fin _sin B Δ D₀ 𝓦 hW i' i h n C τ hP Y hYL hY k j hS w hw
  obtain ⟨⟨hfix, hnp⟩, g, v, hg, rfl, hv⟩ := ((hW.lk i k j).2.lev w).1 hw
  rcases hv with ⟨s, hs, hl⟩ | ⟨a, ha⟩
  · rcases (hS s).1 hs with h0 | ⟨P, hPs, hn⟩
    · refine absurd ((ArtinGaloisProofs.rk5_h.smul_pPlaces g _).2 (ArtinGaloisProofs.rk5_h.ofSeq_pPlaces (.of_forall fun m => ?_))) hnp
      exact ArtinGaloisProofs.rk5_h.p_mem (hl m) (((hW.gr i).1.2.2.2.2.2.1 s).1 h0)
    · obtain ⟨u, hu, e⟩ := eq_smul_ofQ (hW.fits i) hPs hl
      have hgF : g ∈ (𝓦.D i).F := (𝓦.D i).K_le_F (((hW.fits i).K g).2 hg)
      rw [e, smul_smul, unr_smul C (mul_mem hgF hu)]
      exact not_unr (hW.fits i) (hW.fits i') C hP.1 hn
  · exact absurd hfix (not_fixed (D := hW.D i) ha g)
