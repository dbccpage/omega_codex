import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.BlockSpace
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.GaugeRegularParameters.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.GaugedNormalField
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {𝔩 : Ideal (𝔹 O D)}

variable (O) in
def gaugeSet (γ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1) : Set (𝔹 O D) :=
  {r | ∃ v : DistinguishedWildPrimes D, ∃ i k, Out (up v.1.1) i k ∧ r = (uB O D).c v (γ v) i k}

variable (O) in
noncomputable def gaugeIdeal (γ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1) : Ideal (𝔹 O D) := blks O D ⊔ Ideal.span (gaugeSet O γ)

theorem regAt_gauge (U : Uniserial 𝔩) (γ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1)
    (hγ : ∀ v, (γ v).1.1 ∈ v.1.1.place.I ∧ D.K.ε (γ v).1 ≠ 1) :
    RegAt (gaugeIdeal O γ) 𝔩 ∧ (uB O D).w ∉ sat (gaugeIdeal O γ ⊔ 𝔩 ^ 2) 𝔩 :=
  ArtinAllFieldsProofs.RegularParameterCommutators.regAt_main U γ hγ

end ArtinAllFieldsProofs.GaugedNormalField
