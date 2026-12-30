import Gln.ArtinConjecture.GaloisFields.Families.RamificationAndTwists.ConjugationLemmas
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
open scoped Classical Pointwise
noncomputable section
open ArtinGalois.Fam ArtinGaloisProofs.DualRestrictionSymmetry
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open LocalCorrespondence (WD lf)
open ArtinGalois.ReciprocityTheoremAssembly ArtinSoluble

theorem ArtinGaloisProofs.TwistedEulerDegrees.twistDegreeConjSymm_holds : ArtinGaloisProofs.TwistedEulerDegrees.TwistDegreeConjSymm := by
  unfold ArtinGaloisProofs.TwistedEulerDegrees.TwistDegreeConjSymm
  intro _ hF hS B Δ D₀ 𝓦 hW i' i h n C τ _ k _ Y _ _ _ j β _ _ hinv hdcl z hz _ w w' hA hUw wc wc' hAc hUwc H Hc
    hH hHc η₁ η₂ hη
  have hI : AutomorphicInputs := hF.ins
  have hn : 0 < (hW.D i).N := B.fp.out.pos
  have cφ0 := ArtinGaloisProofs.F8_blocks.cuspidal_of_isForm₂ (hW.lk i k j).1.𝓕.anc.2.1.1
  have cφ : @IsAlmostSphericalCuspForm (hW.D i).K _ (hW.D i).N (hW.lk i k j).1.φ := cφ0
  obtain ⟨a0, ε0, r0, hL⟩ := hI.llc.2.2.1
  obtain ⟨V, hV⟩ := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.exists_finiteParameter hn _ cφ.1 cφ.2 r0 w
  obtain ⟨U, hU, -⟩ := (hdcl w w' hA.1 hA.2.1 hA.2.2).1 a0 ε0 r0 hL V hV
  obtain ⟨Vc, hVc⟩ := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.exists_finiteParameter hn _ cφ.1 cφ.2 r0 wc
  obtain ⟨Uc, hUc, -⟩ := (hdcl wc wc' hAc.1 hAc.2.1 hAc.2.2).1 a0 ε0 r0 hL Vc hVc
  set g : AbsGaloisRat := toAbsoluteGalois B.p (𝓦.D i).c with hgdef
  have hgF : g ∈ Gal (hW.D i).F := ((hW.fits i).F _).1 (𝓦.D i).c_mem_F
  have hgal : (hW.D i).IsGal := (hW.𝓕 i k).ok.2
  have hgK : ∀ x ∈ (hW.D i).K, g x ∈ (hW.D i).K := hgal g hgF
  have hginv : ∀ x ∈ (hW.D i).K, g⁻¹ x ∈ (hW.D i).K := hgal g⁻¹ (inv_mem hgF)
  have hg : GalK (hW.D i) g := ⟨hgF, hgK⟩
  have hgE : g ∉ Gal B.E := fun hE => (𝓦.D i).c_notMem_E (((hW.fits i).E _).2 hE)
  obtain ⟨v, g0, hg0, rfl⟩ := ArtinGaloisProofs.SUnitsClassRepresentatives.fixed_decomp hS hz.1
  have hg0K : g0 ∈ (𝓦.D i).K := ((hW.fits i).K g0).2 (by rw [hg0]; exact one_mem _)
  have hw : (⟨v.ideal.under (𝓞 (hW.D i).K), (CharactersWithLocalConditions.under_max (hW.D i).K _).isPrime,
      CharactersWithLocalConditions.under_ne_bot (hW.D i).K _⟩ : RamanujanSelberg.Pl (hW.D i).K) = w := hUw g0 hg0K v _ rfl ⟨inferInstance, rfl⟩
  have hP : Lies v.ideal w := by rw [← hw]; exact ⟨inferInstance, rfl⟩
  have e1 : ((𝓦.D i).c * g0 * (ofAbsGaloisRat B.p g)⁻¹) • Place.ofQ B.p (g • v) = (𝓦.D i).c • (g0 • Place.ofQ B.p v) := by
    rw [← ArtinGaloisProofs.SUnitsClassRepresentatives.ofQ_smul, smul_smul, inv_mul_cancel_right, mul_smul]
  have hk : toAbsoluteGalois B.p ((𝓦.D i).c * g0 * (ofAbsGaloisRat B.p g)⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, hg0, ArtinSoluble.toAbsGaloisRat_ofAbsGaloisRat, mul_one, ← hgdef, mul_inv_cancel]
  have hkK : (𝓦.D i).c * g0 * (ofAbsGaloisRat B.p g)⁻¹ ∈ (𝓦.D i).K := ((hW.fits i).K _).2 (by rw [hk]; exact one_mem _)
  have hwc : (⟨(g • v).ideal.under (𝓞 (hW.D i).K), (CharactersWithLocalConditions.under_max (hW.D i).K _).isPrime,
      CharactersWithLocalConditions.under_ne_bot (hW.D i).K _⟩ : RamanujanSelberg.Pl (hW.D i).K) = wc := hUwc _ hkK (g • v) _ e1.symm ⟨inferInstance, rfl⟩
  have hP'0 : Lies (g • v).ideal wc := by rw [← hwc]; exact ⟨inferInstance, rfl⟩
  have hP' : Lies (g • (v.ideal : Ideal DworkFamily.St.Zb)) wc := by rw [ArtinSoluble.QPlace.smul_ideal] at hP'0; exact hP'0
  obtain ⟨s, hs⟩ := ArtinGaloisProofs.F8B_tw.ex_aut hgK
  obtain ⟨φ', cφ', hcj⟩ := (hI.tw _ _ _ cφ).2.1 g hgK
  obtain ⟨e, V', hdeg, hef, hV', hres⟩ :=
    ((hI.tw _ _ _ cφ).2.2.2.2.2 g s φ' hs cφ' hcj).2 a0 ε0 r0 hL w wc v.ideal V hP hP' hV
  obtain ⟨ξ, cξ, hdu⟩ := (hI.tw _ _ φ' cφ').2.2.1
  obtain ⟨V'', hV'', hdual⟩ := ((hI.tw _ _ φ' cφ').2.2.2.2.1 ξ cξ hdu).2 a0 ε0 r0 hL wc V' hV'
  have hac : ArtinGaloisProofs.InvariantCyclicDescent.HasConjugateParameters B.E g (hW.lk i k j).1.φ ξ := by
    filter_upwards [hcj, ArtinGaloisProofs.InvariantCyclicDescent.eventually_satake_pr cφ, ArtinGaloisProofs.F8_pol.cof_image hgK hdu] with u h1 h2 h3 Q u' hQ hQ'
    rw [ArtinGaloisProofs.InvariantCyclicDescent.ee, if_neg hgE]
    exact ArtinGaloisProofs.InvariantCyclicDescent.satakeParameter_eq cξ (h3 Q u' hQ hQ' _ (h1 Q u' _ hQ hQ' h2))
  have heqv : ArtinGaloisProofs.InvariantCyclicDescent.Eqv ξ (hW.lk i k j).1.φ :=
    ArtinGaloisProofs.InvariantCyclicDescent.ac_det hgK hac (ArtinGaloisProofs.rk_fam.ac_inv (D := hW.D i) hI cφ hinv hg)
  have hVφ : ArtinGalois.Aut.HasFiniteLocalParameter r0 wc (hW.lk i k j).1.φ V'' := localParameter_of_eqv cφ cξ heqv hV''
  have hUc' : WD.IsSum Uc 0 V'' :=
    ArtinGaloisProofs.F8f_ord.sum_iso hUc (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.finiteParameter_unique hn _ cφ.1 hL wc V'' Vc hVφ hVc)
  obtain ⟨σ, hσ⟩ := perm_dual e hU hUc' hres hdual
  obtain ⟨E₁, hE₁⟩ := ArtinGaloisProofs.InertiaCharacterMatching.tw_char (w := w) η₁.1
  obtain ⟨E₂, hE₂⟩ := ArtinGaloisProofs.InertiaCharacterMatching.tw_char (w := wc) η₂.1
  have hEE : ∀ u' u, e.Im u' u → (E₂ u' : ℂ) * (E₁ u : ℂ) = 1 := by
    intro u' u hu
    obtain ⟨i0, hi0⟩ := ArtinGaloisProofs.e_loc3.over_ex w
    obtain ⟨h0, hh0, hh0K⟩ := ArtinGaloisProofs.e_loc3.img_ex hi0 u
    have hc := ArtinGaloisProofs.rk_fam.conj_gal hgal hgF hh0K
    rw [← hE₁ i0 u h0 hi0 hh0, ← hE₂ _ u' _ (over_tr e s hs hef hginv hi0) (img_tr e hu hh0), galoisCharacterValue, galoisCharacterValue, dif_pos hc,
      dif_pos hh0K, hη, character_conj_eq₃ Y η₁ hgF hh0K hc]
    simp
  obtain ⟨P₁, hP₁, hd₁⟩ := eul_deg (B := B) hI hn cφ hL hV hU η₁.1 E₁ hE₁
  obtain ⟨P₂, hP₂, hd₂⟩ := eul_deg (B := B) hI hn cφ hL hVc hUc η₂.1 E₂ hE₂
  rw [hHc η₂ P₂ hP₂, hH η₁ P₁ hP₁, hd₁, hd₂]
  have hiff : ∀ m, (∀ u : (lf w).W, LocalCorrespondence.LF.deg u = 0 → (U m).ρ u 0 0 * (E₁ u : ℂ) = 1) ↔
      (∀ u' : (lf wc).W, LocalCorrespondence.LF.deg u' = 0 → (Uc (σ m)).ρ u' 0 0 * (E₂ u' : ℂ) = 1) := by
    intro m
    constructor
    · intro hm u' hu'
      obtain ⟨u, hu0, him⟩ := im_back e hdeg u' hu'
      have a := hσ m u' u him
      have b := hEE u' u him
      calc (Uc (σ m)).ρ u' 0 0 * (E₂ u' : ℂ)
          = ((Uc (σ m)).ρ u' 0 0 * (E₂ u' : ℂ)) * ((U m).ρ u 0 0 * (E₁ u : ℂ)) := by rw [hm u hu0, mul_one]
        _ = ((Uc (σ m)).ρ u' 0 0 * (U m).ρ u 0 0) * ((E₂ u' : ℂ) * (E₁ u : ℂ)) := by ring
        _ = 1 := by rw [a, b, one_mul]
    · intro hm u hu
      obtain ⟨u', hu0, him⟩ := ArtinGaloisProofs.e_s3.lift_inertia e hdeg (ArtinGaloisProofs.a5_l5s.q_eq e hdeg).symm u hu
      have a := hσ m u' u him
      have b := hEE u' u him
      calc (U m).ρ u 0 0 * (E₁ u : ℂ)
          = ((Uc (σ m)).ρ u' 0 0 * (E₂ u' : ℂ)) * ((U m).ρ u 0 0 * (E₁ u : ℂ)) := by rw [hm u' hu0, one_mul]
        _ = ((Uc (σ m)).ρ u' 0 0 * (U m).ρ u 0 0) * ((E₂ u' : ℂ) * (E₁ u : ℂ)) := by ring
        _ = 1 := by rw [a, b, one_mul]
  refine Finset.card_bij (fun m _ => σ.symm m) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    exact (hiff _).2 (by simpa using hm)
  · intro a _ b _ hab
    exact σ.symm.injective hab
  · intro b hb
    refine ⟨σ b, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact (hiff b).1 hb
