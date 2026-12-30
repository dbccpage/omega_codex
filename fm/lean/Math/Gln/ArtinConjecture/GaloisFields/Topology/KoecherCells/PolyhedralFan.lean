import Gln.ArtinConjecture.GaloisFields.Topology.KoecherCells.Statements

set_option autoImplicit false

open Classical ArtinGalois.TFan

theorem ArtinGalois.TFanR.koecherJ_holds : ArtinGalois.TFanR.KoecherJ := by
  unfold ArtinGalois.TFanR.KoecherJ
  intro hA hSV hF hSu hR hU hL E _ _ _ Ω S h1 h2 h3 h4 h5 h6
  have K : ArtinGalois.TFanR.KoecherHypotheses Ω S := ⟨h1, h2, h3, h4, h5, h6⟩
  have hfaces : ArtinGalois.TFanR.FacesC (ArtinGalois.TFanR.argminCells Ω S) := hF hA E Ω S K
  refine ⟨fun F hFm => (hSV E Ω S K F hFm).1, fun F hFm => (hSV E Ω S K F hFm).2, hfaces, ?_,
    hL hA E Ω S K⟩
  intro x hx
  obtain ⟨F, hFm, t, ht, htx⟩ := hSu hA E Ω S K x hx
  obtain ⟨ℓ, c, hle, heq, hri⟩ := hR E F (t • x) htx
  refine ⟨F.filter (fun v => ℓ v = c), ⟨hfaces F hFm ℓ c hle heq, t, ht, hri⟩, ?_⟩
  rintro F₂ ⟨hF₂, t₂, ht₂, hri₂⟩
  exact hU hA E Ω S K x hx F₂ hF₂ _ (hfaces F hFm ℓ c hle heq) t₂ t ht₂ ht hri₂ hri
