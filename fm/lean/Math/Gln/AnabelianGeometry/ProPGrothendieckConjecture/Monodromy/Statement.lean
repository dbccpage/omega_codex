import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Statement

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.MotivicMarkedExtensions.T1
def ForallFiveMonodromyConditions (R : (_ _ _ _ _ : Prop) → Prop) : Prop := E.AA fun p _ _ _ P _ _ _ _ _ _ _ _ _ _ j π => (∃ g, E.IsSurfaceGroupOfGenus P g) → R (LayerTracesOfCompleteCurves (fun _ f _ => f) p j π) (LayerTracesOfCompleteCurves (fun d _ _ => d) p j π) (LayerTracesOfCompleteCurves (fun _ _ a => a) p j π) (E.Tq p j π) (IsMotivicExtension p j π)
def MonodromyStatementOne : Prop := ForallFiveMonodromyConditions fun f d _ _ _ => f → d
def MonodromyStatementTwo : Prop := ForallFiveMonodromyConditions fun _ d a _ _ => d → a
def MonodromyLemma1 : Prop := ForallFiveMonodromyConditions fun _ _ a q _ => a → q
def MonodromyLemma2 : Prop := ForallFiveMonodromyConditions fun _ _ a _ m => a → m
def MonodromyConditionNecessary : Prop := K.ForallGroupExtensionData fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π _ _ => ∀ l, SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup l Set.univ {{1}} j π → LayerTracesOfCompleteCurves (fun _ _ a => a) p j π
def ForallGaloisExtensionActions (R : ∀ (p : ℕ) [Fact p.Prime] (K κ P E : Type) [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E], (E →* (κ ≃ₐ[K] κ)) → (E →* MulAut P) → Prop) : Prop :=
  E.AA fun p _ K κ P G _ _ _ _ _ _ _ _ _ j π => E.IsProPSurfaceGroup₃ p P → E.Tq p j π → ∀ α : G →* MulAut P, (∀ e d, j (α e d) = e * j d * e⁻¹) → R p K κ P G π α
def CharacterNorm : Prop := ForallGaloisExtensionActions fun p _ _ _ _ _ _ _ _ _ _ _ _ _ α => Kw p α
def HS : Prop := ForallGaloisExtensionActions fun p _ _ _ P G _ _ _ _ _ _ _ π α => ∀ ι (N : Subgroup (G × padicAbsGaloisGroup p)) (U : OpenSubgroup P), ↑N = MotivicMarkedExtensions.PairsOverPlace (p := p) π ι → ∀ ψ ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p U.toSubgroup, IsSimpleOnOpenSubgroups₂ α _ ψ →
  HasWeightsZeroOneAlong₂ (α.comp ((MonoidHom.fst _ _).comp N.subtype)) (·.1.2) _ ψ
def MonodromyLemma3 : Prop := (CharacterNorm → HS → WeightsGiveSimpleParts → E8 → E.T3) ∧ (MonodromyStatementOne → MonodromyStatementTwo → MonodromyLemma1 → MonodromyLemma2 → MonodromyConditionNecessary → E.MonodromyFinalStatement → ClosedSurfaceDenseTraces ∧ ClosedSurfaceFrobeniusTraces) ∧ (K.ClosedSurfaceExamples → MonodromyConditionNecessary → ExistsClosedSurfaceExtension)
end ProPGrothendieck.MonodromyTensorLemmas
