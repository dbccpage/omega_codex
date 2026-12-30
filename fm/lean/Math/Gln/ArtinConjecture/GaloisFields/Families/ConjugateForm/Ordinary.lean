import Gln.ArtinConjecture.GaloisFields.Families.ConjugateForm.LocalCharacters
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.ConjugateFormOrdinary
open ArtinGalois.Fam ArtinGaloisProofs.F8f_ord
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open LocalCorrespondence (lf WD)
open ArtinGaloisProofs.F13_zero (cval)

theorem main : ArtinGalois.Fam.ConjugateForm.ConjugateFormOrdinary₂ := by
  unfold ArtinGalois.Fam.ConjugateForm.ConjugateFormOrdinary₂
  intro _ hI _ _ B D D' c A A' f Y φ0' _
  refine Filter.Eventually.of_forall fun n => ?_
  intro χ χ' φ φ' hSit v w hwv
  obtain ⟨-, hm, hF, hsph, htor, hCu', hCj, ⟨s, hs⟩, hrel, hm', -⟩ := hSit
  have hLLC : LocalCorrespondence.LLC := hI.llc
  have hγK : Y.γ ∈ Gal D.K := Y.hγ.1
  have hγF : Y.γ ∈ Gal D.F := gal_le D.hFK hγK
  have hγE : Y.γ ∈ Gal B.E := gal_le D.hEK hγK
  have hgF : ∀ x ∈ D'.F, Y.γ x ∈ D'.F := Y.cF.2.2.2.1 Y.γ hγF
  have hgK : ∀ x ∈ D'.K, Y.γ x ∈ D'.K := Y.cK.2.2.2.1 Y.γ hγK
  obtain ⟨P, hPm, hPw, hPv⟩ := hwv
  have hPw' : Lies P w := ⟨hPm, hPw⟩
  have hPv' : Lies P v.1 := ⟨hPm, hPv⟩
  obtain ⟨u, hu⟩ := ArtinGaloisProofs.InvariantCyclicDescent.lies_ex (L := D'.K) Y.γ hPm
  obtain ⟨v0, hv0⟩ := ArtinGaloisProofs.InvariantCyclicDescent.lies_ex (L := D'.F) Y.γ hPm
  have hv0P : v0 ∈ D'.P := mem_P Y.L hγF v.2 hPv' hv0
  have hmv : MvP Y.γ v.1 v0 := ⟨P, hPv', hv0⟩
  have huv0 : PlaceLiesAbove u v0 := ⟨_, hu.1, hu.2, hv0.2⟩
  have hback : Y.γ⁻¹ • (Y.γ • P) = P := by rw [smul_smul, inv_mul_cancel, one_smul]
  have hOrd := hF.2.2.2.2.2.1 ⟨v0, hv0P⟩ u huv0
  have hCu : IsAlmostSphericalCuspForm φ := ⟨hF.1, hsph⟩
  have hn0 : 0 < D'.N := ArtinGaloisProofs.F8T_form.n_pos B
  have htw := ((hI.tw D'.K D'.N φ hCu).2.2.2.2.2 Y.γ⁻¹ s φ' hs hCu' hCj).2
  have hAbP : D'.AbP w ↔ D'.AbP u := by
    unfold Datum.AbP
    have h1 := over_iff_of_under_eq D'.hEK hPw' hu (ArtinGaloisProofs.F8_pol.under_smul_fix hγE P)
    simp only [h1]
  obtain ⟨τ, hτc, hτv, hτ⟩ := loc_iso hgF hPv' hv0
  obtain ⟨e0, he0⟩ := ArtinGaloisProofs.F8R_T.ext_exists D'.hFK v0 u huv0
  intro a ε r hL V0 V1' hV0 hAb hNAb
  obtain ⟨V, hV⟩ := ((hI.smo D'.K D'.N φ hn0 hCu).1 a ε r hL u).1
  obtain ⟨e, R, hdeg, hes, hRpar, hR⟩ := htw a ε r hL u w (Y.γ • P) V hu (by rw [hback]; exact hPw') hV
  have hiso : V0.Iso R := ((hI.smo D'.K D'.N φ' hn0 hCu').1 a ε r hL w).2.1 V0 R hV0 hRpar
  have hex : ∀ g' : (lf w).W, ∃ g, e.Im g' g := fun g' => (ArtinGaloisProofs.F8R_T.local_data_consistent.2.1 _ _ e g').exists
  obtain ⟨U0, hU0⟩ := htor u a ε r hL V hV
  have hVN : V.N = 0 := sum_N hU0
  obtain ⟨V1, hV1⟩ : ∃ V1 : WD (lf u) D'.N, (D'.AbP u → V1 = V) ∧ (¬ D'.AbP u → V.IsDual V1) := by
    by_cases hb : D'.AbP u
    · exact ⟨V, fun _ => rfl, fun h => absurd hb h⟩
    · obtain ⟨V1, h1⟩ := ArtinGaloisProofs.F13_zero.ex_dual hVN
      exact ⟨V1, fun h => absurd h hb, fun _ => h1⟩
  obtain ⟨U, hUs, hUunr, hUneb, hUval⟩ := hOrd a ε r hL V V1 hV hV1.1 hV1.2
  obtain ⟨U', hU's, hU'c⟩ := transport hex (D'.AbP w) hR hiso
    ⟨fun h => hV1.1 (hAbP.1 h), fun h => hV1.2 fun h' => h (hAbP.2 h')⟩ ⟨hAb, hNAb⟩ hUs
  have hker : ∀ g, a (lf u) g = 1 → cval (U (lastIndex₂ D')) g = 1 := by
    intro g hg
    have h1 := hUneb e0 he0 1 1 (by simp [LocalCorrespondence.Ext.nm]) g hg
    show (U (lastIndex₂ D')).ρ g 0 0 = 1
    rw [h1, map_one, Units.val_one, map_one]
  refine ⟨U', hU's, ?_, ?_, ?_⟩
  · intro i hi
    refine ArtinGaloisProofs.F13_zero.unr_of (n1_zero _) fun g' hg' => ?_
    obtain ⟨g, hg⟩ := hex g'
    have hdeg0 := ArtinGaloisProofs.DegreeOneTowerBaseChange.im_deg0 hLLC e hg hg'
    apply rho_eq_one_of_characterValue_eq_one
    rw [hU'c i g' g hg]
    show (U i).ρ g 0 0 = 1
    rw [ArtinGaloisProofs.F13_zero.rho_one (hUunr i hi) hdeg0]
    rfl
  · intro e' he' x' u' hu' g' hg'
    obtain ⟨g, hg⟩ := hex g'
    have hnat := ((hLLC.2.2.2.2.2.2 a ε r hL).2 _ _ e).1 g' g hg
    have h0 : ∀ c : D'.F, e0.f (algebraMap D'.F (lf v0).K c) =
        algebraMap D'.K (lf u).K (IntermediateField.inclusion D'.hFK c) := he0
    have h3 : ∀ c : D'.F, e'.f (algebraMap D'.F (lf v.1).K c) =
        algebraMap D'.K (lf w).K (IntermediateField.inclusion D'.hFK c) := he'
    have hsg : ∀ c : D'.F, s (IntermediateField.inclusion D'.hFK (gL hgF c)) =
        IntermediateField.inclusion D'.hFK c := fun c => by
      apply Subtype.ext
      rw [hs]
      show Y.γ.symm (Y.γ (c : Qb)) = c
      exact Y.γ.symm_apply_apply _
    have hcomp : e.f.comp (e0.f.comp τ.toRingHom) = e'.f :=
      hom_ext_dense v.1 _ _ (e.cont.comp (e0.cont.comp hτc)) e'.cont fun c => by
        simp only [RingHom.comp_apply]
        show e.f (e0.f (τ (algebraMap D'.F _ c))) = _
        rw [hτ, h0, hes, hsg, h3]
    have hN : e0.nm ((a (lf u) g : (lf u).Kˣ) : (lf u).K) = τ (e'.nm (u' : (lf w).K)) := by
      rw [hnat, hg', norm_norm_eq_conj_norm e hdeg e0 e' τ hcomp]
    have key := hUneb e0 he0 (uMap τ.toRingHom hτv x') _ (hN.trans (by rw [hu']; rfl)) g rfl
    show cval (U' (lastIndex₂ D')) g' = _
    rw [hU'c _ g' g hg]
    show (U (lastIndex₂ D')).ρ g 0 0 = _
    rw [key, ← chi_rel Y χ χ' hm hm' hrel hgF v ⟨v0, hv0P⟩ hmv τ hτc hτv hτ x']
  · intro x0 z hx0 hz
    obtain ⟨g', hg'⟩ := (hL.1 (lf w)).1 x0
    obtain ⟨g, hg⟩ := hex g'
    have hnat := ((hLLC.2.2.2.2.2.2 a ε r hL).2 _ _ e).1 g' g hg
    have hpK : (B.p : (lf u).K) ≠ 0 := by
      rw [← map_natCast (algebraMap D'.K (lf u).K)]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hn0.ne')
    obtain ⟨g0, hg0⟩ := (hL.1 (lf u)).1 (Units.mk0 _ hpK)
    have exists_place_above₆ : a (lf u) g = a (lf u) g0 := by
      apply Units.ext
      rw [hnat, hg', hx0, hg0, Units.val_mk0, localNorm_natCast, hdeg, pow_one]
    have hz' : z = cval (U (lastIndex₂ D')) g0 := by
      rw [← hz g' hg']
      show cval (U' (lastIndex₂ D')) g' = _
      rw [hU'c _ g' g hg, cval_eq_of_artin_eq a hker exists_place_above₆]
    have hval0 := hUval (Units.mk0 _ hpK) (cval (U (lastIndex₂ D')) g0) rfl
      (fun g1 hg1 => cval_eq_of_artin_eq a hker (hg1.trans hg0.symm))
    rw [hz', hval0]
    simp only [a_last χ hm, a_last χ' hm', fs_const, card_ind hgK hPw' hu]

end ArtinGaloisProofs.ConjugateFormOrdinary

theorem ArtinGalois.Fam.ConjugateForm.pOrd_holds : ArtinGalois.Fam.ConjugateForm.ConjugateFormOrdinary₂ := by
  unfold ArtinGalois.Fam.ConjugateForm.ConjugateFormOrdinary₂
  exact ArtinGaloisProofs.ConjugateFormOrdinary.main
