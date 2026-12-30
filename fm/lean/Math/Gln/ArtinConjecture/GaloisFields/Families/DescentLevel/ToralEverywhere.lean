import Gln.ArtinConjecture.GaloisFields.Families.DescentLevel.CharactersAwayFromP
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.CyclicDescentLevel
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine DecompositionGroupAt)
open ArtinGalois.Fam
open LocalCorrespondence (lf WD)
open LocalCorrespondence.LF (deg)
open ArtinGaloisProofs.F8T_tower
open ArtinGaloisProofs.TotallyRamifiedTowerDescent
open ArtinGalois.Fam.FixedComponentDescentParts

theorem descentToralEverywhere : ArtinGalois.Fam.CyclicDescentLevel.DescentToralEverywhere₂ := by
  unfold ArtinGalois.Fam.CyclicDescentLevel.DescentToralEverywhere₂ ForallCyclicExtensionSetting
  intro _ hyp B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hspl hk g Q hg hQ hQa hgQ S h hq hS hf
    χ' x' φ' hanc happ hQx hx' hint φ hinv hbcφ
  obtain ⟨hUp, hI, -, -, -, hAF, -, -, -, -, -, -, h101, -, -, -, -⟩ := hyp
  obtain ⟨k, rfl⟩ := hk
  have hpp : B.p.Prime := B.fp.out
  have hn : 0 < D.N := hpp.pos
  haveI : IsTotallyComplex D.K := ArtinGaloisProofs.CyclicTowerPrimeRefinement.totCx_of_le D.hEK
  have ht : PrimeDegreeTower D.K D'.K := ArtinGaloisProofs.TotallyRamifiedTowerDescent.tw_pow hpp k PrimeDegreeTower.refl Y.cK
  have hoff := fun w hwP => inertial_characters_away_from_p hUp hI hAF h101 Y 𝓕' hs' hanc happ hbcφ w hwP
  refine ⟨fun w => ?_, fun w hw ar ε r hL V hV U hU i x z hx hz => ?_⟩
  · by_cases hwP : D.LiesAbovePlaceSet₂ D.P w
    · obtain ⟨v, hv, hov⟩ := hwP
      obtain ⟨P, w', hP', rfl⟩ := above Y.cK.1 w
      have hpv := ArtinGaloisProofs.f6_64.P_p D hv
      obtain ⟨Q1, -, hQ1K, hQ1F⟩ := hov
      have hPF : P.under (𝓞 D.F) = v.asIdeal := by
        rw [ArtinGaloisProofs.CyclicDescentUnramified.under_eq D.hFK (under_lies Y.cK.1 hP').2, ← ArtinGaloisProofs.CyclicDescentUnramified.under_eq D.hFK hQ1K, hQ1F]
      have hpP : (B.p : Zb) ∈ P := by
        rw [← hPF, Ideal.under_def, Ideal.mem_comap, map_natCast] at hpv
        exact hpv
      have hD : DecompositionGroupAt P ⊓ Gal D.K ≤ Gal D'.K := fun g hg => by
        have h1 := hspl P ⟨hP'.1, hpP⟩ ⟨hg.1, gal_anti D.hFK hg.2⟩
        show g ∈ D'.K.fixingSubgroup
        rw [Y.hK, IntermediateField.fixingSubgroup_sup]
        exact ⟨hg.2, h1⟩
      exact descendP hI hn P hP' hD φ ht le_rfl φ' hbcφ (by rw [(placeUnder_refl_and_residueDegree_refl w').1]; exact hanc.2.2.2.2.2 w')
    · exact (hoff w hwP).1
  · have hwP : ¬ D.LiesAbovePlaceSet₂ D.P w := by
      rintro ⟨v2, hv2, ho2⟩
      obtain ⟨v, hv, ho⟩ := hw
      have := ArtinGaloisProofs.CyclicTowerPrimeRefinement.place_below_unique₂ D.hFK ho ho2
      exact hv.2 (this ▸ hv2)
    obtain ⟨U0, hU0, hθ⟩ := (hoff w hwP).2 ar ε r hL V hV
    obtain ⟨g', hg'⟩ := (hL.1 (lf w)).1 x
    have hd : deg g' = 0 := (ArtinGaloisProofs.f43.deg_zero hL.1 g').2 (by rw [hg']; exact hx)
    have hz' : (U i).ρ g' 0 0 = z := hz g' hg'
    have hr := (ArtinGaloisProofs.F13_zero.sum_roots hU g').symm.trans (ArtinGaloisProofs.F13_zero.sum_roots hU0 g')
    have hmem : ArtinGaloisProofs.F13_zero.cval (U i) g' ∈
        (Finset.univ : Finset (Fin D.N)).val.map (fun j => ArtinGaloisProofs.F13_zero.cval (U0 j) g') := by
      rw [← hr]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
    obtain ⟨j0, -, hj0⟩ := Multiset.mem_map.1 hmem
    obtain ⟨θ, hθ1, hθ2⟩ := hθ j0
    obtain ⟨i0, hi0⟩ := ArtinGaloisProofs.e_loc3.over_ex w
    have he := hθ2 i0 g' _ hi0 hd (img_spec hi0 g')
    rw [galoisCharacterValue, dif_pos (img hi0 g').2] at he
    have hzθ : z = ((θ (img hi0 g') : ℂˣ) : ℂ) := by
      rw [← hz']
      exact (hj0.symm.trans he)
    rw [← map_pow, hzθ, ← Units.val_pow_eq_pow_val, ← map_pow θ, hθ1 _ (pow_gal' Y.cK _), Units.val_one,
      map_one]

end ArtinGaloisProofs.CyclicDescentLevel
