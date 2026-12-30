import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.Assembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.StatementPart02

namespace ProPGrothendieck.MonodromyTensorLemmas.B
open ProPGrothendieck.MotivicMarkedExtensions.T1
theorem forall_surface_extensions_of {R : (_ _ _ : Prop) → Prop} (h : ∀ d f a : Prop, (a → d ∧ f) → a → R d f a) (k : E.AA fun p _ _ _ P _ _ _ _ _ _ _ _ _ _ j π => (∃ g, E.IsSurfaceGroupOfGenus P g) → LayerIdempotentTraces R p j π → LayerIdempotentTraces (fun _ _ a => a) p j π)
    (tq : MonodromyLemma4) (mt : MonodromyLemma5) (pe : MonodromyStatementFive) (nc : MonodromyConditionNecessary) (en : E.B.MonodromyFinalStatementVariant) : ForallIdempotentSurfaceExtensions R ∧ ForallClosedSurfaceExtensions R := by
  have A : ForallIdempotentSurfaceExtensions R := by
    intro K κ P E _ _ _ _ _ _ _ _ _ _ j π x nf g a b g2 pre
    have s : ∃ g, MonodromyTensorLemmas.E.IsSurfaceGroupOfGenus P g := ⟨g, g2, a, b, pre⟩
    refine ⟨fun ⟨l, _, gm⟩ => (Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)).mono fun p o => ?_, fun i => (en K κ P E j π x nf g a b g2 pre).2 (Set.Infinite.mono ?_ (i.sdiff (Set.finite_singleton 2)))⟩
    · have : Fact p.Prime := ⟨o.1⟩
      exact ⟨‹_›, pe p K κ P E j π o.2 x s R (trace_condition_mono h (nc p g K κ P E j π a b o.2 x g2 pre l gm))⟩
    rintro p ⟨⟨_, t⟩, o⟩
    have t := k p K κ P E j π o x s t
    exact ⟨‹_›, tq p K κ P E j π o x s t, mt p K κ P E j π o x s t⟩
  refine ⟨A, ?_⟩
  intro K κ P E _ _ _ _ _ _ _ _ _ _ j π x nf g a b g2 pre
  refine ⟨fun ⟨l, _, gm⟩ => (Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)).mono fun p o => ?_, fun i => (A K κ P E j π x nf g a b g2 pre).2 (Set.Infinite.mono ?_ (i.sdiff (Set.finite_singleton 2)))⟩
  · have : Fact p.Prime := ⟨o.1⟩
    exact ⟨‹_›, trace_condition_mono h (nc p g K κ P E j π a b o.2 x g2 pre l gm)⟩
  rintro p ⟨⟨_, t⟩, o⟩
  exact ⟨‹_›, pe p K κ P E j π o x ⟨g, g2, a, b, pre⟩ R t⟩
theorem dense_and_frobenius_traces_of (tf : MonodromyStatementThree) (td : MonodromyStatementFour) (tq : MonodromyLemma4) (mt : MonodromyLemma5) (pe : MonodromyStatementFive) (nc : MonodromyConditionNecessary) (en : E.B.MonodromyFinalStatementVariant) : (IdempotentDenseTraces ∧ ClosedSurfaceDenseTraces) ∧ IdempotentFrobeniusTraces ∧ ClosedSurfaceFrobeniusTraces :=
  ⟨forall_surface_extensions_of (fun _ _ _ h a => (h a).1) td tq mt pe nc en, forall_surface_extensions_of (fun _ _ _ h a => (h a).2) (fun p _ K κ P E _ _ _ _ _ _ _ _ _ _ _ j π o x s t => td p K κ P E j π o x s (tf p K κ P E j π o x s t)) tq mt pe nc en⟩
end ProPGrothendieck.MonodromyTensorLemmas.B
