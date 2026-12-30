import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CoefficientExtension.LargeCoefficients
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CoefficientExtension.Transport
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CoefficientExtension.Crystalline
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CoefficientExtension.PowerSeries
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CoefficientExtension.GaloisClosure
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CoefficientExtension.PrimeQuotient
set_option autoImplicit false
set_option maxHeartbeats 800000
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.BMid IsLocalRing

theorem ArtinGalois.BMid.enlarge_holds : ArtinGalois.BMid.Enlarge := by
  unfold ArtinGalois.BMid.Enlarge AllData
  intro p hp d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ h E₀ hE₀
  obtain ⟨E', hE, h0, fd', G, _, _, act, hfix, hinv⟩ := ArtinGaloisProofs.B3large.fieldStep S.E E₀ S.fd hE₀
  haveI := h.pts.dom
  obtain ⟨C, φ₁, z₀, z₁, hCdom, hφ₁, hz₀, hz₁, hφ₁a⟩ :=
    ArtinGaloisProofs.B3large.tensStep hE S.fd fd' act hfix hinv S.B x₀ x₁
  haveI := hCdom
  obtain ⟨B', φ₂, y₀, y₁, hB'dom, hφ₂, hy₀, hy₁, hφ₂a, onto⟩ := ArtinGaloisProofs.B3large.psStep C fd' z₀ z₁
  obtain ⟨S', w₀, w₁, s₀, s₁, hle, hat⟩ := ArtinGaloisProofs.B3large.transport h hE fd' B' (φ₂.comp φ₁)
    (fun b hb => hφ₂ _ (hφ₁ b hb)) y₀ y₁
    (fun b => by rw [RingHom.comp_apply, hy₀, hz₀])
    (fun b => by rw [RingHom.comp_apply, hy₁, hz₁]) hB'dom onto
    (fun P hP => ArtinGaloisProofs.B3large.crys_up hE S.fd fd' (φ₂.comp φ₁)
      (fun o => by rw [RingHom.comp_apply, hφ₁a, hφ₂a]) (h.crys P hP))
  exact ⟨S', w₀, w₁, s₀, s₁, le_trans h0 hle, hat⟩

theorem ArtinGalois.BMid.n_large_holds : ArtinGalois.BMid.N_large := ArtinGaloisProofs.B3large.nLarge
