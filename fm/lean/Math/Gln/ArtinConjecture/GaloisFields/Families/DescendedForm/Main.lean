import Gln.ArtinConjecture.GaloisFields.Families.DescendedForm.Toral
import Gln.ArtinConjecture.GaloisFields.Families.DescendedForm.WeightAndFixedVector
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescendedFormExistence ArtinGalois.Fam.DescendedForm
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine)
open ArtinGaloisProofs.DescendedForm

theorem ArtinGalois.Fam.DescendedForm.n_join_holds : ArtinGalois.Fam.DescendedForm.N_join := by
  intro hO hBk
  unfold ArtinGalois.Fam.DescendedFormExistence.DescForm
  intro hCan hUp hI hCoefficientRingProperties hWeightRingProperties hT h0 hSP B D c A φ0 hSeed K1 K2 _ _ h1 h12 h2 l hl hc hsol φ1 φ2 hd1 hd2 hb12 χ hχ
  refine Filter.Eventually.of_forall fun n Φ φ hF hSph hUnr hb => ?_
  have hN : 0 < D.N := ArtinGaloisProofs.F13_zero.n_pos B D
  have hF1 : D.F ≤ K1 := le_sup_right.trans h1
  have hine := ine A h1 h2
  have unrd : ∀ w : RamanujanSelberg.Pl K1, (∀ w' : RamanujanSelberg.Pl K2, PlaceLiesAbove w' w → UnrAt w' Φ) → UnrAt w φ :=
    fun w hu => unr_down hI h12 hc hl hN hb hine w hu
  have notin : ∀ (Z : Set (RamanujanSelberg.Pl D.F)) (w : RamanujanSelberg.Pl K1) (w' : RamanujanSelberg.Pl K2),
      ¬ (D.sub K1 h1 (h12.trans h2)).LiesAbovePlaceSet₂ Z w → PlaceLiesAbove w' w → ¬ (D.sub K2 (h1.trans h12) h2).LiesAbovePlaceSet₂ Z w' :=
    fun Z w w' hw hov ⟨v, hv, hv'⟩ => hw ⟨v, hv, ov_of_ov_of_ov_tower hF1 h12 hov hv'⟩
  have unrS : ∀ w : RamanujanSelberg.Pl K1, ¬ (D.sub K1 h1 (h12.trans h2)).LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w → UnrAt w φ := fun w hw =>
    unrd w fun w' hov => by
      obtain ⟨-, ψ, hψ, hψ0, a, ha⟩ := hF.2.2.2.1 w' (notin _ w w' hw hov)
      exact ⟨a, ψ, hψ, hψ0, ha⟩
  refine ⟨φ, hb, ⟨hb.1, hF.2.1, wt_down hI D h1 h12 h2 hc hl χ hb hF.2.2.1, fun w hw => ?_, ?_, ?_, ?_⟩,
    hb.2.2.1, ?_, ?_⟩
  · obtain ⟨a, ψ, hψ, hψ0, ha⟩ := unrS w hw
    exact ⟨hb.2.2.1, ψ, hψ, hψ0, a, ha⟩
  · refine exists_vector_fixed_at_unramified_places hI D h1 (h12.trans h2) ⟨hb.1, hb.2.2.1⟩ fun w hw => unrd w fun w' hov => hUnr w' ?_
    obtain ⟨v, ⟨hvS, hvP⟩, hov0⟩ := hw
    rintro ⟨v', hv', hov'⟩
    obtain rfl := eq_of_over_of_over (hF1.trans h12) (place_over_trans hF1 hov hov0) hov'
    rcases hv' with hv' | hv'
    · exact hvP hv'
    · simp only [Datum.AuxiliaryPlaceSet₂] at hv'
      split_ifs at hv' with hn0
      · exact hv'
      · obtain ⟨i, rfl⟩ := hv'
        exact D.qS i n hvS
  · intro v w hov
    have hd := dec_p A h1 h2 w (p_mem A v w hov)
    exact hO hI hT B D K1 K2 h1 h12 h2 l hl hc χ φ Φ hb v w hov hd
      (tor_down hI h12 hc hl hN hb w hd fun w' hov' =>
        tor_P (D := D.sub K2 (h1.trans h12) h2) hF v w' (place_over_trans hF1 hov' hov))
      fun w' hov' => hF.2.2.2.2.2.1 v w' (place_over_trans hF1 hov' hov)
  · intro i w hn0 hov
    have hd := dec_q h1 h2 i n w hov
    exact hBk hI hT B D K1 K2 h1 h12 h2 l hl hc χ φ Φ hb i n w hn0 hov hd
      (tor_down hI h12 hc hl hN hb w hd fun w' hov' =>
        tor_R (D := D.sub K2 (h1.trans h12) h2) hF i hn0 w' (place_over_trans hF1 hov' hov))
      fun w' hov' => hF.2.2.2.2.2.2 i w' hn0 (place_over_trans hF1 hov' hov)
  · exact fun w hw => unrd w fun w' hov => hUnr w' (notin _ w w' hw hov)
  · intro w' w e a' hdeg ha'
    obtain ⟨a, ha⟩ := unrS w.1 w.2
    haveI : IsTotallyComplex K1 := ArtinGaloisProofs.F13_zero.isTotallyComplex_of_le (le_sup_left.trans h1)
    obtain ⟨σ, η, hσ1, hσ2, hη⟩ := ArtinGaloisProofs.F8T_tower.step_data hl hc
    have hs := ((hI.loc K1 K2 h12 l σ η hl hc hσ1 hσ2 hη D.N).1 φ Φ hb).1 w'.1 w.1 e a hdeg ha
    exact ⟨a, ha, ArtinGaloisProofs.QuadraticDescentOffP.satAt_unique hI.smo hN ⟨hb.2.1, hb.2.2.2.1⟩ ha' hs⟩
