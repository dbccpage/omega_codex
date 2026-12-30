import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparisonAllPrimes
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Values
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Profiniteness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter
open scoped Classical
namespace ArtinAllFieldsLemmas.CharacterIntegralValue
open ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.G

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem near_iff {χ : G →* ℂ_[p]ˣ} (hχ : Cont χ) (r : ℝ) (U : OpenSubgroup G) :
    (∀ g, ∀ u ∈ U, ‖(χ (g * u) : ℂ_[p]) - (χ g : ℂ_[p])‖ ≤ r) ↔ ∀ u ∈ U, ‖(χ u : ℂ_[p]) - 1‖ ≤ r := by
  refine ⟨fun h u hu => by simpa using h 1 u hu, fun h g u hu => ?_⟩
  rw [map_mul, Units.val_mul, show (χ g : ℂ_[p]) * χ u - χ g = χ g * (χ u - 1) by ring, norm_mul,
    ArtinAllFieldsLemmas.KatzUniquenessValues.char_norm hχ, one_mul]
  exact h u hu

theorem hasInt_eq {χ : G →* ℂ_[p]ˣ} (hχ : Cont χ) (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) :
    HasInt θ (fun g => (χ g : ℂ_[p])) = HasVal θ χ := by
  funext v
  exact propext ⟨fun h n U hU => h n U ((near_iff hχ _ U).2 hU), fun h n U hU => h n U ((near_iff hχ _ U).1 hU)⟩

end ArtinAllFieldsLemmas.CharacterIntegralValue

theorem ArtinAllFieldsProofs.Z.G.charIntegralEqValueAllPrimes_holds : ArtinAllFieldsProofs.Z.G.CharIntegralEqValueAllPrimes := by
  unfold ArtinAllFieldsProofs.Z.G.CharIntegralEqValueAllPrimes ArtinAllFieldsProofs.Z.G.CharIntegralEqValue
  intro p _ K _ _ S Θ χ hχ
  have : CompactSpace (ArtinAllFieldsProofs.Z.Gal K S) := (ArtinAllFieldsProofs.Z.U.headProfinite_holds K S).1
  unfold ArtinAllFieldsProofs.Z.G.integ ArtinAllFieldsProofs.Z.val
  rw [ArtinAllFieldsLemmas.CharacterIntegralValue.hasInt_eq hχ]
