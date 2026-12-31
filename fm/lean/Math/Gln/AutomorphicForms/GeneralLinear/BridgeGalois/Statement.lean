import Gln.AutomorphicForms.GeneralLinear.BridgeGalois.InfinitesimalCharacters
import Gln.Reciprocity.AllWeights.GaloisRepresentations.ElementaryDefinition.Defs

namespace GeneralLinearForms.InfinitesimalCharacterComparison
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison ReciprocityAllWeights.RankinSelbergTransfers

def Claim : Prop := ∀ (C : Type) [Ops C] [TopologicalSpace C] (c : Fin 2 → C), IsComplex c →
  ∀ (E T : Type) [Ops E] [Ops T] [TopologicalSpace T] (d : Nat) (b : Fin d → E) (ι : E → T) (ε : T), IsAdeles b ι ε →
  ∀ (f : Form C ι) (x : C), IsReal x → Unramified ε f → Algebraic ε (c 1) f x →
  ∀ (Ω : Type) [Ops Ω] (κ : E → Ω) (ℓ : Nat) (A : C → Prop), IsClosure κ → IsAdic ℓ A → HasRep κ ε f ℓ A

end GeneralLinearForms.InfinitesimalCharacterComparison
