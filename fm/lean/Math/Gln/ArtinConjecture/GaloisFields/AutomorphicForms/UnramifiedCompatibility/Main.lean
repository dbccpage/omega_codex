import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedCompatibility.ComponentTransfer
set_option autoImplicit false
noncomputable section
open NumberField DworkFamily.St Polynomial
open LocalCorrespondence (lf)

theorem ArtinGalois.AutomorphyLiftingGlobalData.satakeCompatibilityOfSphericalCusp_holds : ArtinGalois.AutomorphyLiftingGlobalData.SatakeCompatibilityOfSphericalCusp := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.SatakeCompatibilityOfSphericalCusp
  intro hA hSp
  obtain ⟨hLLC, hLE, -, hSR, -⟩ := hA
  unfold ArtinGalois.AutomorphyLiftingGlobalData.UnramifiedSatakeCompatibility
  intro p _ F _ ι f ρ P v a hbel hP hv hsat
  obtain ⟨a', ε, r, hL⟩ := hLLC.2.2.1
  obtain ⟨hsph, -, -, hloc⟩ := hbel
  obtain ⟨χ, hχc, hχu, hχs⟩ := hSp F f.n f.φ v a f.pos f.cusp hsph hsat
  have hχsph : ArtinGalois.Aut.Sph χ := (hχu.and hsph).mono fun u ⟨h, b, hb⟩ => ⟨b, h b hb⟩
  obtain ⟨σ, hσ⟩ := hLE F f.n f.φ v f.cusp hsph
  have hσχ : ArtinGalois.Aut.Loc v χ σ := ArtinGaloisProofs.UnipotentCharpolySatake.loc_transfer hσ hχc.ne hχsph hχu
  obtain ⟨hVU, hroots⟩ := hSR F f.n χ v a hχc hχsph hχs a' ε r hL (r _ _ σ)
    ⟨σ, hσχ, ArtinGaloisProofs.UnipotentCharpolySatake.iso_refl _⟩
  obtain ⟨i, θ, hov, himg, hdeg, hind⟩ := ArtinGaloisProofs.UnipotentCharpolySatake.model F v P hP hv.symm
  have hb := hloc a' ε r hL v σ i hσ hov
  refine ⟨fun hp => ?_, fun j hp hj => ArtinGaloisProofs.UnipotentCharpolySatake.part2 hP θ himg hdeg hind hVU hroots (hb.2 ?_) j hj⟩
  · have hpv : (p : 𝓞 F) ∉ v.asIdeal := by
      rw [hv, Ideal.under, Ideal.mem_comap, map_natCast]; exact hp
    obtain ⟨h1, h2⟩ := ArtinGaloisProofs.UnipotentCharpolySatake.part1 hP θ himg hdeg hVU hroots (hb.1 hpv)
    refine ⟨h1, fun g hg => ?_⟩
    rw [h2 g hg]
    congr 1
    simp [RegularReciprocity.St.heckePoly]
  · rw [hv, Ideal.under, Ideal.mem_comap, map_natCast]; exact hp

theorem ArtinGalois.AutomorphyLiftingGlobalData.satakeCompatibilityOfDictionary_holds : ArtinGalois.AutomorphyLiftingGlobalData.SatakeCompatibilityOfDictionary := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.SatakeCompatibilityOfDictionary
  intro hA
  exact ArtinGalois.AutomorphyLiftingGlobalData.satakeCompatibilityOfSphericalCusp_holds hA ArtinGaloisProofs.UnipotentCharpolySatake.spSph
