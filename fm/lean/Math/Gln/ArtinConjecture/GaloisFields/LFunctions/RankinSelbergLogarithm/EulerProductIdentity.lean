import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.FrobeniusTraces
set_option autoImplicit false

theorem ArtinGalois.EulerProductComparison.rankinSelberg_euler_product_identity : ArtinGalois.EulerProductComparison.I2N := by
  unfold ArtinGalois.EulerProductComparison.I2N ArtinGalois.EulerProductComparison.I2
  intro hT hNP k _ _ a ε r hL f g η hf hg hη Φ hΦ w hwf hwg z hz
  obtain ⟨φ, ψ, ψ', hφ, hψ, ⟨hnn, hdv, -⟩, hten⟩ := hη
  obtain ⟨hUf, hSf, hPf⟩ := ArtinGaloisProofs.i2.form_data hT hNP hL f hf.1 φ hφ w hwf (Φ w) (hΦ w)
  obtain ⟨hUg, hSg, hPg⟩ := ArtinGaloisProofs.i2.form_data hT hNP hL g hg.1 ψ hψ w hwg (Φ w) (hΦ w)
  have key := ArtinGaloisProofs.i2.local_main' hnn hUf hUg hSf hSg (hdv w) (hten.1 w) (Φ w) (hΦ w) _ _ hPf hPg z hz
  unfold ArtinGalois.EulerProductComparison.ls ArtinGalois.EulerProductComparison.tm ArtinGalois.EulerProductComparison.dl
  exact key
