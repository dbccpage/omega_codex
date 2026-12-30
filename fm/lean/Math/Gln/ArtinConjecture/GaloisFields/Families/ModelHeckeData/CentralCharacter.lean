import Gln.ArtinConjecture.GaloisFields.Families.ModelHeckeData.CentralConjugation
import Gln.ArtinConjecture.GaloisFields.Families.ModelHeckeData.CentralFrobenius
set_option autoImplicit false

theorem ArtinGalois.J3.f_R_hecke_central_holds : ArtinGalois.J3.F_R_hecke_central := by
  unfold ArtinGalois.J3.F_R_hecke_central
  intro B Δ c G Bz hF M
  obtain ⟨ζ, hζ, he⟩ := M.central
  refine ⟨ArtinGaloisProofs.FrobeniusHeckeCoefficient.cont M hζ.1 he, fun g => ?_, fun w hw φ hφ => ?_⟩
  · apply eq_inv_of_mul_eq_one_left
    apply Units.ext
    rw [Units.val_mul, Units.val_one, ArtinGaloisProofs.FrobeniusHeckeCoefficient.cen_eq M he, ArtinGaloisProofs.FrobeniusHeckeCoefficient.cen_eq M he, ← map_mul, ← Units.val_mul]
    have hx : M.S.c * (ArtinGaloisProofs.FrobeniusHeckeCoefficient.ι M g).1 * M.S.c⁻¹ ∈ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D :=
      (ArtinGaloisProofs.FrobeniusHeckeCoefficient.mem_K_iff_mem_GK M _).1 (M.S.cK g).2
    have e : ArtinGaloisProofs.FrobeniusHeckeCoefficient.ι M (M.S.cK g) = ⟨_, hx⟩ := rfl
    rw [e, ArtinGaloisProofs.FrobeniusHeckeCoefficient.anti hF M hζ _ hx, inv_mul_cancel, Units.val_one, map_one]
  · apply M.e.injective
    rw [he φ (ArtinGaloisProofs.FrobeniusHeckeCoefficient.ι M φ) rfl, ArtinGaloisProofs.FrobeniusHeckeCoefficient.frob hF M hζ w hw φ hφ]
    simp [Polynomial.coeff_map]
