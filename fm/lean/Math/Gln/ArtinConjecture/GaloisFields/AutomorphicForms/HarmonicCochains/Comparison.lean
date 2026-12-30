import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.ComparisonMap
set_option autoImplicit false
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
open scoped Matrix.Norms.Operator
noncomputable section
theorem ArtinGalois.HarmonicFormComparison.cochainIffHarmonicOfParts_holds : ArtinGalois.HarmonicFormComparison.CochainIffHarmonicOfParts := by
  intro hL hR B D j wt V _ _ σ ρi U Uw S f A hn hH M hw ι ev Yf tw hι hev hY htw hd i clR hr _ hrep ω
  have h0 : ArtinGalois.HarmonicFormComparison.FormTransportPremises D j wt σ ρi U Uw S f A M ι ev Yf tw hr := ⟨hH, hn, hw, hι, hev, hY, htw, hd, hrep⟩
  constructor
  · exact hL D j wt σ ρi U Uw S f A hn M ι ev Yf tw i hr h0 ω
  · rintro ⟨y, hy, hyω⟩
    exact hR D j wt σ ρi U Uw S f A hn M ι ev Yf tw i hr h0 ω y hy hyω
end
