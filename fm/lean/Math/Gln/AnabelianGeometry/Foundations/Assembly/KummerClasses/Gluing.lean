import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

section ZsB

variable {p : ℕ} {F : Type} [Field F] {ka K' : Type} [Field ka] [Field K'] [Algebra ka K']
  [Algebra F K'] {c : F}

def ConclusionOnGeometricStabilizer (p : ℕ) (c : F) (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c))
    (K'' : IntermediateField K' (Cl K')) : Prop :=
  ∃ (j' : Cl (RatFunc F) → Cl K') (N : ℕ) (f : Cl K'), ConstIso p j' ∧ 1 ≤ N ∧
    f ≠ 0 ∧ f ∈ K'' ⊔ IntermediateField.adjoin K' (kSet (K := K') p) ∧
    ∀ n : ℕ, ¬ p ∣ n → ∀ y : MaximalSolvablePrimeToPExtension₂ p c, (y : Cl (RatFunc F)) ^ n = ratFuncVariableInClosure →
      ∀ w : Cl K', w ^ n = f → ∀ g ∈ barPart (K := K') p ⊤, g ∈ K''.fixingSubgroup →
        j' ((th g y : Cl (RatFunc F)) / y) ^ N = g w / w

end ZsB

def ExistsKummerSourceFiniteExt : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (F : Type) [Field F] [Finite F] [CharP F p] (c : F),
    (∀ i, 1 ≤ i → i < p → c ^ (p ^ i) ≠ c) →
  ∀ (ka K' : Type) [Field ka] [Finite ka] [Field K'] [Algebra ka K'] [Algebra F K'],
    B.IsFunField ka K' → ∀ (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) j, KummerReductionHypotheses p c th j →
    ∃ (K'' : IntermediateField K' (Cl K')) (X : Src K''),
      SrcAx p X ∧ Far X ∧ Ind X ∧ KummerClassPullback th j K'' X

def LocalConclusionOfSource : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (F : Type) [Field F] [Finite F] [CharP F p] (c : F),
    (∀ i, 1 ≤ i → i < p → c ^ (p ^ i) ≠ c) →
  ∀ (ka K' : Type) [Field ka] [Finite ka] [Field K'] [Algebra ka K'] [Algebra F K'],
    B.IsFunField ka K' → ∀ (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) j, KummerReductionHypotheses p c th j →
    ∀ (K'' : IntermediateField K' (Cl K')) (X : Src K''), SrcAx p X → Far X → Ind X →
      KummerClassPullback th j K'' X → ¬ Free X → ConclusionOnGeometricStabilizer p c th K''

def ConclusionNormDescent : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (F : Type) [Field F] [Finite F] [CharP F p] (c : F),
    (∀ i, 1 ≤ i → i < p → c ^ (p ^ i) ≠ c) →
  ∀ (ka K' : Type) [Field ka] [Finite ka] [Field K'] [Algebra ka K'] [Algebra F K'],
    B.IsFunField ka K' → ∀ (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) j, KummerReductionHypotheses p c th j →
    ∀ (K'' : IntermediateField K' (Cl K')), FiniteDimensional K' K'' →
      ConclusionOnGeometricStabilizer p c th K'' → Concl p c th

theorem kummerSourceDichotomy_of_normDescent (hS : ExistsKummerSourceFiniteExt) (hL : LocalConclusionOfSource) (hN : ConclusionNormDescent) : KummerSourceDichotomy := by
  intro p hp F _ _ _ c hc ka K' _ _ _ _ _ hK th j hI
  obtain ⟨K'', X, hX, hF, hInd, hk⟩ := hS p hp F c hc ka K' hK th j hI
  by_cases hFr : Free X
  · exact Or.inr ⟨K'', X, hX, hF, hInd, hFr, hk⟩
  · exact Or.inl (hN p hp F c hc ka K' hK th j hI K'' hk.1
      (hL p hp F c hc ka K' hK th j hI K'' X hX hF hInd hk hFr))

end KummerReductionSourceData
end G
end PadicSections
