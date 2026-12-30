import Gln.ArtinConjecture.GaloisFields.Families.TraceApproximation.CharacterSums
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Matrix
open scoped Classical
noncomputable section
open ArtinGalois.Fam ArtinGaloisProofs.InertiaCharacterMatching
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open LocalCorrespondence (lf WD)

theorem ArtinGalois.Fam.TwistedEulerPolynomialsAnalytic.pLoc_holds : ArtinGalois.Fam.TwistedEulerPolynomialsAnalytic.TraceApproximationForProduct := by
  unfold ArtinGalois.Fam.TwistedEulerPolynomialsAnalytic.TraceApproximationForProduct
  intro _ hUp hIns _hO _hS hFk B D c 𝔊 φ0 𝓕 w η _hpw _hS0 hlev ar ε r hL
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  have h21 : IsFamilyThroughForm C 𝓕.χ0 φ0 𝓕.toCmp := ((hFk B D c H C 𝓕.can h0).2 φ0 𝓕).1
  obtain ⟨-, -, -, -, x0, -, -, -, -, hd⟩ := h21
  have hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w := by
    obtain ⟨v, hv, hnn⟩ := hlev
    have := 𝓕.ok.1.1 v hnn
    exact ⟨v, ⟨Finset.mem_coe.mpr this.1, this.2⟩, hv⟩
  have hn : 0 < D.N := (Fact.out : B.p.Prime).pos
  obtain ⟨f0, hf0, -⟩ := 𝓕.hx0.1.2
  obtain ⟨n0, hn0, -⟩ := hf0.exists
  have hcu0 := ArtinGaloisProofs.F8_blocks.cuspidal_of_isForm₂ hn0
  obtain ⟨V0, hV0⟩ := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.exists_finiteParameter hn φ0 hcu0.1 hcu0.2 r w
  obtain ⟨U0, hU0⟩ := 𝓕.anc.2.2.2.2.2 w ar ε r hL V0 hV0
  obtain ⟨i0, hi0⟩ := ArtinGaloisProofs.e_loc3.over_ex w
  obtain ⟨Φ0, hΦ0⟩ := (hIns.llc.2.1.1 (lf w)).2.2
  obtain ⟨g0, hg0, -⟩ := ArtinGaloisProofs.e_loc3.img_ex hi0 Φ0
  refine ⟨fun j u => (U0 j).ρ u 0 0, ?_, ⟨i0, Φ0, g0, hi0, hΦ0, hg0⟩, ?_⟩
  · intro j u hu
    refine 𝓕.ico w hw ar ε r hL V0 hV0 U0 hU0 j (ar (lf w) u) _ (ArtinGaloisProofs.f42.v_of_deg hL.1 hu) ?_
    intro g hg
    exact ArtinGaloisProofs.F8_blocks.chv_eq_of_artin_eq hL (U0 j) hg
  intro χ x Fs hA
  obtain ⟨hcl, hlim, hinv⟩ := hA
  have hcls : 𝓕.toCmp.Cls C χ (x.comp (algebraMap 𝓕.A 𝓕.TT)) := ⟨hcl.1, hcl.2.1, hcl.2.2⟩
  obtain ⟨f, hf, hl⟩ := hlim
  have hapx : 𝓕.toCmp.IsApproximantSequence χ (x.comp (algebraMap 𝓕.A 𝓕.TT)) Fs :=
    ⟨⟨f, hf, hl⟩, (hf.and hinv).mono fun n h => ⟨(ArtinGaloisProofs.F8_blocks.cuspidal_of_isForm₂ h.1.1).2, h.2⟩⟩
  filter_upwards [hd χ _ Fs hcls hapx, hf] with n hn' hfn
  obtain ⟨-, hsame, htor⟩ := hn'
  have hcu := ArtinGaloisProofs.F8_blocks.cuspidal_of_isForm₂ hfn.1
  obtain ⟨V, hV⟩ := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.exists_finiteParameter hn (Fs n) hcu.1 hcu.2 r w
  refine ⟨V, hV, fun V' hV' => ?_⟩
  obtain ⟨U1, hU1⟩ := htor w ar ε r hL V' hV'
  obtain ⟨X, hX⟩ := (hsame w hw).1 ar ε r hL V' V0 hV' hV0
  obtain ⟨U, hU, hθ⟩ := match_perm hU1 hU0 hX
  refine ⟨U, hU, hθ, fun i Φ g hi hΦ hg => eul η hθ ?_ i Φ g hi hΦ hg⟩
  intro ar' ε' r' hL' W hW
  obtain ⟨σ, hσ, hiso⟩ := hW
  have hW' : ArtinGalois.Aut.HasFiniteLocalParameter r w (Fs n) W :=
    ⟨σ, hσ, ArtinGaloisProofs.StrongMultiplicityOneSatake₂.wdIso_trans (hIns.llc.2.2.2.2.2.1 ar ε r ar' ε' r' hL hL' _ _ σ) hiso⟩
  exact ArtinGaloisProofs.F8f_ord.sum_iso hU (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.finiteParameter_unique hn (Fs n) hcu.1 hL w W V' hW' hV')
