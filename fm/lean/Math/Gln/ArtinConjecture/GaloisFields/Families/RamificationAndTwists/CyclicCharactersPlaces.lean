import Gln.ArtinConjecture.GaloisFields.Families.RamificationAndTwists.TotalRamificationTransport
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical Pointwise NumberField
noncomputable section

namespace ArtinGaloisProofs.TwistedEulerDegrees
open ArtinGalois.ReciprocityTheoremAssembly ArtinGaloisProofs.TotalRamificationTransport
open DworkFamily.St (Gal Ine)
open ArtinGalois.Fam (Lies)

theorem cyclic_characters_places_holds₂ : ArtinGaloisProofs.TwistedEulerDegrees.CyclicCharacterIdentification := by
  unfold ArtinGaloisProofs.TwistedEulerDegrees.CyclicCharacterIdentification
  intro _ _fin _sin B Δ D₀ 𝓦 hW i' i h n C τ hP k hcard Y hYL hYγ hY
  haveI : NeZero (B.p ^ n) := ⟨pow_ne_zero n (Fact.out : B.p.Prime).ne_zero⟩
  let φ := red (hW.fits i) C
  have hφ : Function.Surjective φ := red_surj (hW.fits i) C τ hP.2.2.2
  have hker := red_eq_one (hW.fits i) C (hW.fits i') hP.1 Y.hK
  let ι : (𝓦.cf k).O →+* ℂ := (B.iC.toRingHom).comp (𝓦.cf k).O.subtype
  have hι : Function.Injective ι := B.iC.injective.comp Subtype.val_injective
  let e₁ : {g : Gal (hW.D i).K →* ℂˣ // φ.ker ≤ g.ker} ≃ Y.Ch := Equiv.subtypeEquivRight fun g =>
    ⟨fun hg x hx => hg ((hker x).2 hx), fun hg x hx => hg x ((hker x).1 hx)⟩
  let e : (Multiplicative (ZMod (B.p ^ n)) →* (𝓦.cf k).Oˣ) ≃ Y.Ch :=
    (Equiv.ofBijective _ (toC_bijective ι hι hcard)).trans ((φ.liftOfSurjective hφ).symm.trans e₁)
  have key : ∀ η, (e η).1 = (toC ι η).comp φ := fun η => rfl
  refine ⟨e, fun η η' hη => ?_, fun η g => ?_, fun η => ⟨fun hη => ?_, ?_⟩⟩
  · ext g
    have hg : toAbsoluteGalois B.p (ofAbsGaloisRat B.p g.1) = g.1 := toAbsGaloisRat_ofAbsGaloisRat g.1
    have hx : toAbsoluteGalois B.p (ofAbsGaloisRat B.p g.1) ∈ Gal (hW.D i).K := by rw [hg]; exact g.2
    have h1 := hη ⟨ofAbsGaloisRat B.p g.1, ((hW.fits i).K _).2 hx⟩ hx
    rw [key]
    show (η' g : ℂ) = _
    rw [show (⟨toAbsoluteGalois B.p (ofAbsGaloisRat B.p g.1), hx⟩ : Gal (hW.D i).K) = g from Subtype.ext hg] at h1
    exact h1.symm
  · rw [key, key]
    show Units.map ι.toMonoidHom (η (φ g))⁻¹ = (Units.map ι.toMonoidHom (η (φ g)))⁻¹
    exact map_inv _ _
  · refine e.injective (Subtype.ext (MonoidHom.ext fun g => ?_))
    rw [hη g, key]
    exact (map_one (Units.map ι.toMonoidHom)).symm
  · rintro rfl g
    rw [key]
    exact map_one (Units.map ι.toMonoidHom)

theorem cyclic_characters_places_holds : ArtinGaloisProofs.TwistedEulerDegrees.Ppl := by
  unfold ArtinGaloisProofs.TwistedEulerDegrees.Ppl
  intro _ _fin sin B Δ D₀ 𝓦 hW i' i h n C τ hP k hcard Y hYL hYγ hY j β hβ _ _ _
  have f := hW.fits i
  have f' := hW.fits i'
  refine ⟨fun z hz ht => ⟨⟨?_, ?_⟩, totRam_smul C (𝓦.D i).c_mem_F ht⟩, fun z hz ht => ?_⟩
  · obtain ⟨l, hl⟩ := hz.1
    exact ⟨l, by rw [Place.char_smul, hl]⟩
  · exact fun hc => hz.2 ((ArtinGaloisProofs.rk5_h.smul_pPlaces _ _).1 hc)
  obtain ⟨v, g, hg, rfl⟩ := ArtinGaloisProofs.SUnitsClassRepresentatives.fixed_decomp sin hz.1
  obtain ⟨w, hw⟩ := ArtinGaloisProofs.rk5_h.under_place (K := (hW.D i).K) v
  obtain ⟨w', hw'⟩ := ArtinGaloisProofs.rk5_h.under_place (K := (hW.D i').K) v
  have hgK : g ∈ (𝓦.D i).K := (f.K g).2 (by rw [hg]; exact one_mem _)
  have hgK' : g ∈ (𝓦.D i').K := (f'.K g).2 (by rw [hg]; exact one_mem _)
  refine ⟨w, w', ⟨fun hp => ?_, ⟨v.ideal, v.isMaximal, hw'.2, hw.2⟩, fun P hP' s hs => ?_⟩, ?_, ?_⟩
  · exact hz.2 ((ArtinGaloisProofs.rk5_h.smul_pPlaces g _).2
      (ArtinGaloisProofs.rk5_h.ofSeq_pPlaces (.of_forall fun _ => ArtinGaloisProofs.rk5_h.p_mem hw hp)))
  · haveI := hP'.1.isPrime
    haveI := v.isMaximal.isPrime
    obtain ⟨σ, hσ, eσ⟩ := CharactersWithLocalConditions.trans_primes (hW.D i).K v.ideal P (hw.2.trans hP'.2.symm)
    have eq' : σ • v = (⟨P, hP'.1⟩ : QPlace) := QPlace.ext eσ.symm
    have ht' : C.TotRam (Place.ofQ B.p ⟨P, hP'.1⟩) := by
      have h1 := totRam_smul C (inv_mem ((𝓦.D i).K_le_F hgK)) ht
      rw [inv_smul_smul] at h1
      have h2 := totRam_smul C ((𝓦.D i).K_le_F ((f.K (ofAbsGaloisRat B.p σ)).2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact hσ))) h1
      rwa [ArtinGaloisProofs.SUnitsClassRepresentatives.ofQ_smul, eq'] at h2
    obtain ⟨x, hxI, hxπ⟩ := totRam_inertia (𝓦.D i) C ht' (red f C ⟨s, hs⟩)
    have hxK := (f.K _).1 x.2
    refine ⟨toAbsoluteGalois B.p x, Subgroup.mem_inf.2 ⟨toGQ_mem_I_of_mem_I hxI, hxK⟩, ?_⟩
    refine (red_eq_one f C f' hP.1 Y.hK ((⟨toAbsoluteGalois B.p x, hxK⟩ : Gal (hW.D i).K)⁻¹ * ⟨s, hs⟩)).1 ?_
    rw [map_mul, map_inv, red_toGQ_eq_pi f C x hxK, hxπ, inv_mul_cancel]
  · have hv : Place.ofQ B.p v ∉ (𝓦.D i').pR := by
      rintro (hc | hc)
      · exact hz.2 ((ArtinGaloisProofs.rk5_h.smul_pPlaces g _).2 hc)
      · obtain ⟨a, ha⟩ := (f'.R _).1 hc
        exact ArtinGaloisProofs.DecompositionInertiaTransport.not_fixed (v := fun _ => v) ha g hz.1
    have hlev : Place.ofQ B.p v ∉ (𝓦.D i').pR ∪ (𝓦.Y i' k).lev := by
      rintro (hc | hc)
      · exact hv hc
      · exact hv (ArtinGaloisProofs.rk5_h.sr_sub (hW.gr i') f' (((hW.l₀ i' k).lev _).1 hc).2)
    rw [(𝓦.Y i' k).H_smul _ hlev g hgK']
    exact (hW.l₀ i' k).H (fun _ => v) (fun _ => w') (fun _ => hw')
      (ArtinGaloisProofs.rk5_h.off_of_notMem (hW.gr i') f' (fun _ => hw') hv)
  · intro a ha u w₀ he hu
    have e1 : (a⁻¹ * g) • Place.ofQ B.p v = Place.ofQ B.p u := by rw [mul_smul, inv_smul_eq_iff]; exact he
    have e2 : toAbsoluteGalois B.p (a⁻¹ * g) • v = u := ArtinGaloisProofs.SUnitsClassRepresentatives.smul_ofQ_eq e1
    have hm : toAbsoluteGalois B.p (a⁻¹ * g) ∈ Gal (hW.D i).K := (f.K _).1 (mul_mem (inv_mem ha) hgK)
    refine IsDedekindDomain.HeightOneSpectrum.ext (hu.2.symm.trans (Eq.trans ?_ hw.2))
    rw [← e2]
    exact under_smul hm v.ideal

end ArtinGaloisProofs.TwistedEulerDegrees
