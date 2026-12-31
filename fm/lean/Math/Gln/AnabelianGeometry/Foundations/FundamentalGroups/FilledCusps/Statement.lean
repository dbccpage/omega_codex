import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FilledCusps.GenusAndCusps
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

namespace PadicSections.G.Kal

open B HR MultiplicityOne₂ Fin1 FrattiniFrame

def FilledCuspSectionWitnessDescent : Prop := ∀ (l : ℕ) [Fact l.Prime] (m n : ℕ) (K : Type) [Field K] (S : Set (ValuationSubring K))
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π : E →* HE.GK K) (c : Fin n → π.ker), Continuous π → Function.Surjective π → InertiaInnerOutside π S → GenusZeroNumberField.Keeps π c →
    (∃ g, HasWt l π c False g) → ∀ σ : Fin m → Fin n, Function.Injective σ → ∀ i₀, i₀ ∉ Set.range σ →
  ∃ (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : IsTopologicalGroup E') (_ : CompactSpace E') (_ : T2Space E')
    (_ : TotallyDisconnectedSpace E') (q : E →* E') (π' : E' →* HE.GK K) (c' : Fin m → π'.ker) (s : HE.GK K →* E'),
    Continuous π' ∧ Function.Surjective q ∧ π'.comp q = π ∧ InertiaInnerOutside π' S ∧ IsUnramifiedSection S π' s ∧
    (∀ e : E, (∀ x, x ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i₀ ↔ MulAut.conjNormal e x ∈ GenusZeroNumberField.KernelMarkedClosure π.ker c i₀) → s (π e) = q e) ∧
    ∀ (C : Cv l) lab Q al ph e, FrobeniusMarkingWitness π c C (Set.range lab) lab Q al ph e → twHypS (Set.range (lab ∘ σ)) →
      ∃ al' ph' W, FrobeniusMarkingWitness π' c' C (Set.range (lab ∘ σ)) (lab ∘ σ) Q al' ph' (s (π e)) ∧ CurveTraceFormula.lies W (lab i₀) ∧ CurveTraceFormula.keeps ph' 1 W ∧
        ∀ a b : C.L, ph (algebraMap _ _ a) = algebraMap _ _ b → ph' (algebraMap _ _ a) = algebraMap _ _ b
def Sec2Of : Prop := HermiteFrobeniusOpenSubgroup → GenusOneMatchingNumberField → FilledCuspSectionWitnessDescent → FilledCuspIsSectionWithPoint

end PadicSections.G.Kal
