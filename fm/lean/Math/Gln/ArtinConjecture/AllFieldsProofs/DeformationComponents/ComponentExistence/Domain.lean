import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.KisinRingQuotient.PrimeQuotient
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem componentExistence_domain : ST.componentOfMinimalPrime₃ (p := p) := by
  intro C w 𝒦 _ E hE kr sm 𝔮 hq geo
  have : 𝔮.IsPrime := hq.1.1
  have hp := ArtinAllFieldsProofs.KisinRingPrimeQuotient.p_not_mem_min kr hq
  refine ⟨ArtinAllFieldsProofs.KisinRingPrimeQuotient.quot kr 𝔮 hp, ArtinAllFieldsProofs.KisinRingPrimeQuotient.fam kr 𝔮 hp,
    ⟨ArtinAllFieldsProofs.KisinRingPrimeQuotient.fam_lift kr 𝔮 hp, ArtinAllFieldsProofs.KisinRingPrimeQuotient.fam_crys kr 𝔮 hp, ArtinAllFieldsProofs.KisinRingPrimeQuotient.fam_geo kr 𝔮 hp geo,
      ArtinAllFieldsProofs.KisinRingPrimeQuotient.fam_gen kr 𝔮 hp, ArtinAllFieldsProofs.KisinRingPrimeQuotient.fam_max kr 𝔮 hp sm hq⟩, fun f hf => ?_⟩
  obtain ⟨x, rfl⟩ := ArtinAllFieldsProofs.KisinRingPrimeQuotient.exists_algPt kr 𝔮 hp f hf
  exact ⟨x, ArtinAllFieldsProofs.KisinRingPrimeQuotient.pt_fam kr 𝔮 hp x⟩

end ArtinAllFieldsProofs.CrystallinePath
