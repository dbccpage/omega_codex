import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CyclicExtension
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.Measures
set_option autoImplicit false
namespace ArtinGalois.ReciprocityTheoremAssembly
def H_Alg : Prop := SIn → Alg
def H_R0_2 : Prop := SIn → FA.TwistedTraceHypothesesSpecialPrime → FA.TwistedTraceLemmaSpecialPrime → R0_2
def CongruenceAndDescentFromMeasures : Prop := SelmerAssemblyInputs → MeasureSectionConclusions ∧ ∀ (p : ℕ) [Fact p.Prime] (𝓦 : FamilySystem p), 𝓦.Laws → Meas 𝓦 →
  𝓦.Cong ∧ ∀ 𝔰 : CyclicExtensionSetting 𝓦, 𝔰.Step1 → 𝔰.Down
end ArtinGalois.ReciprocityTheoremAssembly
