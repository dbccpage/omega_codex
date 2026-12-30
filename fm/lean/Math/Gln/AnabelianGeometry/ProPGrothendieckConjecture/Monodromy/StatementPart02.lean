import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.MainPart03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.StatementPart02

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.B
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.MotivicMarkedExtensions.T1
def ForallSixMonodromyConditions (R : (_ _ _ _ _ _ : Prop) → Prop) : Prop := E.AA fun p _ _ _ P _ _ _ _ _ _ _ _ _ _ j π => (∃ g, E.IsSurfaceGroupOfGenus P g) →
  R (LayerIdempotentTraces (fun _ f _ => f) p j π) (LayerIdempotentTraces (fun d _ _ => d) p j π) (LayerIdempotentTraces (fun _ _ a => a) p j π) (E.B.LayerTraceIsCurveCoefficient p j π) (IsMotivicExtension p j π) (∀ R, LayerTracesOfCompleteCurves R p j π → LayerIdempotentTraces R p j π)
def MonodromyStatementThree : Prop := ForallSixMonodromyConditions fun f d _ _ _ _ => f → d
def MonodromyStatementFour : Prop := ForallSixMonodromyConditions fun _ d a _ _ _ => d → a
def MonodromyLemma4 : Prop := ForallSixMonodromyConditions fun _ _ a q _ _ => a → q
def MonodromyLemma5 : Prop := ForallSixMonodromyConditions fun _ _ a _ m _ => a → m
def MonodromyStatementFive : Prop := ForallSixMonodromyConditions fun _ _ _ _ _ e => e
def ForallGaloisGroupExtensions₂ (R : ∀ (p : ℕ) [Fact p.Prime] (K κ P E : Type) [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E], (E →* (κ ≃ₐ[K] κ)) → (E →* MulAut P) → Prop) : Prop :=
  E.AA fun p _ K κ P G _ _ _ _ _ _ _ _ _ j π => E.IsProPSurfaceGroup₃ p P → E.B.LayerTraceIsCurveCoefficient p j π → ∀ α : G →* MulAut P, (∀ e d, j (α e d) = e * j d * e⁻¹) → R p K κ P G π α
def NormOfCharacter : Prop := ForallGaloisGroupExtensions₂ fun p _ _ _ _ _ _ _ _ _ _ _ _ _ α => Kw p α
def HS : Prop := ForallGaloisGroupExtensions₂ fun p _ _ _ P G _ _ _ _ _ _ _ π α => ∀ ι (N : Subgroup (G × padicAbsGaloisGroup p)) (U : OpenSubgroup P), ↑N = MotivicMarkedExtensions.PairsOverPlace (p := p) π ι → ∀ ψ ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p U.toSubgroup, IsSimpleOnOpenSubgroups₂ α _ ψ →
  HasWeightsZeroOneAlong₂ (α.comp ((MonoidHom.fst _ _).comp N.subtype)) (·.1.2) _ ψ
end ProPGrothendieck.MonodromyTensorLemmas.B
