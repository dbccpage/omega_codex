import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.StatementPart02
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Assembly.Part03
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Statement


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.E.B
open Filter Topology Module ProPGrothendieck.CurveTowers ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)

section
variable (p : ℕ) [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (j : P →* E) (π : E →* (κ ≃ₐ[K] κ))

def RootInclusionAtEveryPrime : Prop := HasRelatedCurveActionAtEveryPrime p j π fun O e _ _ _ ρ => ∀ α, IsLayerEigenvalue j O e α → ρ.HasEigenvalue α

end

def ForAllLayerActionSettingsVariantAtEveryPrime (R : (_ _ _ _ _ : Prop) → Prop) : Prop := AAAtEveryPrime fun p _ _ _ P _ _ _ _ _ _ _ _ _ _ j π => (∃ g, IsSurfaceGroupOfGenus P g) ∨ IsProPSurfaceGroup₃ p P → R (LayerCohomologyFromCurvesAtEveryPrime p j π) (LayerTraceIsCurveCoefficient p j π) (RootInclusionAtEveryPrime p j π) (AuxiliaryRootCondition p j π) (IsInertiaUnipotent p j π)

def LayerRootLemma1AtEveryPrime : Prop := ForAllLayerActionSettingsVariantAtEveryPrime fun _ s e _ _ => s → e

def LayerRootLemma2AtEveryPrime : Prop := ForAllLayerActionSettingsVariantAtEveryPrime fun _ _ e z u => e → z ∧ u

def T3AtEveryPrime : Prop := AAAtEveryPrime fun p _ _ _ P _ _ _ _ _ _ _ _ _ _ j π => IsProPSurfaceGroup₃ p P → LayerTraceIsCurveCoefficient p j π → HasWeightsZeroOne₃ p j π

end ProPGrothendieck.MonodromyTensorLemmas.E.B
