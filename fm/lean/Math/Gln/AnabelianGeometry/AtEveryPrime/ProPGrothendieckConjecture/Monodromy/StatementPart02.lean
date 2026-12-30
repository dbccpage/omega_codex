import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.StatementPart02
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Statement


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.B
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.MotivicMarkedExtensions.T1

def ForallGaloisGroupExtensions₂AtEveryPrime (R : ∀ (p : ℕ) [Fact p.Prime] (K κ P E : Type) [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E], (E →* (κ ≃ₐ[K] κ)) → (E →* MulAut P) → Prop) : Prop :=
  E.AAAtEveryPrime fun p _ K κ P G _ _ _ _ _ _ _ _ _ j π => E.IsProPSurfaceGroup₃ p P → E.B.LayerTraceIsCurveCoefficient p j π → ∀ α : G →* MulAut P, (∀ e d, j (α e d) = e * j d * e⁻¹) → R p K κ P G π α

def NormOfCharacterAtEveryPrime : Prop := ForallGaloisGroupExtensions₂AtEveryPrime fun p _ _ _ _ _ _ _ _ _ _ _ _ _ α => Kw p α

def HSAtEveryPrime : Prop := ForallGaloisGroupExtensions₂AtEveryPrime fun p _ _ _ P G _ _ _ _ _ _ _ π α => ∀ ι (N : Subgroup (G × padicAbsGaloisGroup p)) (U : OpenSubgroup P), ↑N = MotivicMarkedExtensions.PairsOverPlace (p := p) π ι → ∀ ψ ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p U.toSubgroup, IsSimpleOnOpenSubgroups₂ α _ ψ →
  HasWeightsZeroOneAlong₂ (α.comp ((MonoidHom.fst _ _).comp N.subtype)) (·.1.2) _ ψ

end ProPGrothendieck.MonodromyTensorLemmas.B
