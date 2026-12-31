import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.Defs
import Gln.ArtinConjecture.GaloisFields.Parts.Part03
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralForms.UnramifiedParameters

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedAnchorFamily
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem baseChange_self₂ {K : DworkFamily.St.Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (hC : IsAlmostSphericalCuspForm φ) : IsCuspidalBaseChange₃ φ φ := by
  refine ⟨hC.1, hC.1, hC.2, hC.2, Filter.Eventually.of_forall fun w' w f a ho ha => ?_⟩
  obtain rfl := ArtinGaloisProofs.DescentQuadraticField.eq_of_over_self (F := K) ho.1
  have h1 : 1 < Ideal.absNorm w'.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm w'
  have hf : f = 1 := (Nat.pow_eq_self_iff h1).1 ho.2.symm
  subst hf
  simpa using ha

variable {B : Base} {D : Datum B} {S : Finset (RamanujanSelberg.Pl D.F)} {h : D.S0 ⊆ S} {hq : ∀ i n, D.q i n ∉ S}
  {nn : Ideal (𝓞 D.F)} {hnn : nn ≠ ⊥}

def arithCharacterAtBaseLevel (χ : Arith (D.lev S h hq nn hnn)) : Arith D :=
  { μ := χ.μ, δ := χ.δ, cμ := χ.cμ, cδ := χ.cδ, fδ := χ.fδ, χ := χ.χ, fχ := χ.fχ, m := χ.m, m0 := χ.m0, eq := χ.eq }

theorem form_D {n : ℕ} {χ : Arith (D.lev S h hq nn hnn)} {φ : RamanujanSelberg.G D.K D.N → ℂ}
    (hu : ∀ w, ¬ D.LiesAbovePlaceSet₂ ↑D.S0 w → ArtinGalois.Aut.Unr w φ) (hh : HasLevelFixedVector D φ)
    (hF : IsForm (D := D.lev S h hq nn hnn) n χ φ) : IsForm n (arithCharacterAtBaseLevel χ) φ :=
  ⟨hF.1, hF.2.1, hF.2.2.1, fun w hw => hu w fun ⟨v, hv, ho⟩ => hw ⟨v, Or.inl hv, ho⟩, hh, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2⟩

theorem hasFixedVector_of_unramified (hI : AutomorphicInputs) {φ : RamanujanSelberg.G D.K D.N → ℂ} (hC : IsAlmostSphericalCuspForm φ) (hu : ∀ w, ¬ D.LiesAbovePlaceSet₂ D.P w → UnrAt w φ) : HasLevelFixedVector D φ := by
  have hN : 0 < D.N := by show 0 < B.p; have := B.h7; omega
  obtain ⟨ψ, hψ, hCψ, hsat⟩ := (hI.smo D.K D.N φ hN hC).2.2
  refine ⟨ψ, hψ, hCψ.1.ne, fun w hw k hk g => ?_⟩
  obtain ⟨a, ha⟩ := hu w (in_not_P D hw)
  exact (hsat w a ha).2.1 k (ArtinGaloisProofs.F8B_lev.congruenceSet_subset_integralPoints w hk) g

set_option maxHeartbeats 800000 in
theorem lev [CanP] (hUp : Up) (hI : AutomorphicInputs) (hS : WeightRingProperties) (hAF : FamilyThroughAnchorTheorems) (h91 : FamilyBaseChangeTheorem) (h92 : FamilyChangeOfDatum) :
    ArtinGalois.Fam.F12_three.Lev := by
  intro B D c S h hq nn hnn 𝔊1 φ 𝓕1 hOK hGal _ hu
  obtain ⟨hinv, hold, hfin, hδ, hna, htor⟩ := id 𝓕1.anc
  have hCu : IsAlmostSphericalCuspForm φ := ⟨hold.1.1, ArtinGaloisProofs.F8F_rec.sph_of_form (D := D.lev S h hq nn hnn) hold.1⟩
  have hunr : ∀ w, ¬ D.LiesAbovePlaceSet₂ ↑D.S0 w → ArtinGalois.Aut.Unr w φ := fun w hw => by
    obtain ⟨a, x, hx, hx0, ha⟩ := hu w (not_P D hw)
    exact ⟨hCu.2, x, hx, hx0, a, ha⟩
  have hU : HasLevelFixedVector D φ := hasFixedVector_of_unramified hI hCu hu
  have hold' : IsOld (arithCharacterAtBaseLevel 𝓕1.χ0) φ := ⟨form_D hunr hU hold.1, hold.2.mono fun n hn => form_D hunr hU hn⟩
  have hanc : Anchor (arithCharacterAtBaseLevel 𝓕1.χ0) φ := ⟨hinv, hold', hfin, hδ, hna, htor⟩
  have hlev : ∀ n, (arithCharacterAtBaseLevel 𝓕1.χ0).Lev n := fun n x => by
    show 𝓕1.χ0.δ _ = 1
    rw [hδ]; rfl
  obtain ⟨𝔊, hcan⟩ := hUp.ex B D c hOK
  obtain ⟨H, C, rfl, hC0, -⟩ := hUp.spec B D c 𝔊 hOK hcan
  obtain ⟨hpt, hint⟩ := 𝓕1.hx0
  have hoh : ContainsEigenvalues c (arithCharacterAtBaseLevel 𝓕1.χ0) φ := by
    refine integers_contain_values_of_occurrence hI hS hC0 hfin hlev hCu hold' (fun g hg a => ?_) ?_
    · exact sr_mem (D := D.lev S h hq nn hnn) hS hfin hpt.2 (fun t => hint _) hg a
    · exact (cof_not_in D S).mono fun u hu' a ha i h0 hi =>
        (mem_Oof_iff_mem_and_norm_le_one.1 (good_mem (D := D.lev S h hq nn hnn) hpt.2 (fun t => hint _) hu' ha h0 hi)).1
  obtain ⟨𝓖, h𝓖⟩ := (hAF B D c H C hcan hC0).1 (arithCharacterAtBaseLevel 𝓕1.χ0) φ hOK hGal hanc hoh
    fun w ⟨v, hv, ho⟩ => 𝓕1.ico w ⟨v, ⟨h hv.1, hv.2⟩, ho⟩
  let L := lid D S h hq nn hnn
  have hbc : IsCuspidalBaseChange₃ φ φ := baseChange_self₂ hCu
  have hμ : ∀ g, 𝓕1.χ0.μ g = 𝓖.χ0.μ (L.ν (g, 1)).1 := fun g => by rw [h𝓖]; rfl
  obtain ⟨f, hf, -⟩ := ((h91 B D c _ φ 𝓖 (D.lev S h hq nn hnn) L (containsBadPlacesAbove_lev D S h hq nn hnn) 𝓕1.ok.1 𝓕1.ok.2 φ hbc
    hold.1.2.2.2.2.1 (fun w hw => hunr w fun ⟨v, hv, ho⟩ => hw ⟨v, h hv, ho⟩) hna).2 𝔊1 𝓕1.can).2 𝓕1 hμ
  have hb : Function.Bijective f :=
    (h92 B D c _ φ 𝓖).1 (D.lev S h hq nn hnn) L 𝔊1 φ 𝓕1 f rfl rfl (containsBadPlacesAbove_lev D S h hq nn hnn) hbc hf
  refine ⟨C.loci, 𝓖, RingEquiv.ofBijective f hb, fun s => ?_, fun w hw => ?_⟩
  · rw [RingEquiv.ofBijective_apply, hf.1.1 s, lid_sm_eq_self]
  show (𝓕1.FamilyHeckePolynomial w).map f = 𝓖.FamilyHeckePolynomial w
  by_cases hoff : Off (D.lev S h hq nn hnn) w
  · refine (powRoots_one (hf.1.2 w w 1 hoff ?_ ?_)).symm
    · exact hoff.mono fun n hn ⟨v, hv, ho⟩ => hn ⟨v, hv.imp (fun hv => h hv) id, ho⟩
    · exact Filter.Eventually.of_forall fun n => ⟨ArtinGaloisProofs.DescentQuadraticField.over_refl (F := D.K) (w n), (pow_one _).symm⟩
  · have hin : ∀ᶠ n in NatHyperfilter₂, (D.lev S h hq nn hnn).LiesAbovePlaceSet₂ (↑S ∪ D.AuxiliaryPlaceSet₂ n) (w n) :=
      (Ultrafilter.eventually_not.2 hoff).mono fun n hn => not_not.1 hn
    have hin' : ∀ᶠ n in NatHyperfilter₂, D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) (w n) := by
      filter_upwards [hin, hw] with n ⟨v, hv, ho⟩ hnS
      rcases hv with hv | hv
      · exact absurd ⟨v, hv, ho⟩ hnS
      · exact ⟨v, Or.inr hv, ho⟩
    rw [ht_one (D.lev S h hq nn hnn) 𝓕1 w hin, ht_one D 𝓖 w hin', Polynomial.map_one]

end ArtinGaloisProofs.UnramifiedAnchorFamily

theorem ArtinGalois.Fam.F12_three.n_Lev_holds : ArtinGalois.Fam.F12_three.N_Lev := by
  unfold ArtinGalois.Fam.F12_three.N_Lev
  intro _ hUp hI _ hS hAF _ _ _ h91 h92
  exact ArtinGaloisProofs.UnramifiedAnchorFamily.lev hUp hI hS hAF h91 h92
