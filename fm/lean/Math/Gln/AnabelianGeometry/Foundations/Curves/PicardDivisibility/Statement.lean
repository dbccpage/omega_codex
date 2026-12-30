import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.FrobeniusExtension

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def FunctionFieldBaseChange₂ : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (g : ℤ), B.IsFunField k L → B.IsGenus k L g →
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [Algebra k κ], ∃ (F : Type) (_ : Field F) (_ : Algebra κ F) (_ : Algebra L F)
    (up : B.HPlace k L → B.HPlace κ F), B.IsFunField κ F ∧ B.IsGenus κ F g ∧
    (∀ a : k, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a)) ∧
    Subfield.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) = ⊤ ∧
    (∀ x : B.HPlace k L, (up x).1.comap (algebraMap L F) = x.1) ∧
    (∀ f : L, f ≠ 0 → dvF κ (algebraMap L F f) = Finsupp.mapDomain up (dvF k f)) ∧
    ∀ e : L →ₐ[k] κ, ∃ θ : B.HPlace κ F, ∀ f : L, algebraMap L F f ∈ θ.1 ∧ vl θ (algebraMap L F f) = e f

def PicardDivisibilityPointCriterion : Prop := ForAllConstantFieldExtensions fun k L κ F _ _ _ _ _ _ _ _ => ∀ (w : ValuationSubring κ) (u : ValuationSubring F) (rd : u →+* L)
  (rp : B.HPlace κ F → B.HPlace k L) (up : B.HPlace k L → B.HPlace κ F) (m n : ℕ) (v : Fin m → B.HPlace κ F),
  IsConstantReduction (k := k) (L := L) w u rd rp → (n : k) ≠ 0 → (∀ y : B.HPlace k L, (up y).1.comap (algebraMap L F) = y.1) →
  (∀ f : L, f ≠ 0 → dvF κ (algebraMap L F f) = Finsupp.mapDomain up (dvF k f)) →
  Function.Injective (fun i : Fin m => rp (v i)) →
  Module.finrank k (B.LSp (∑ i : Fin m, Finsupp.single (rp (v i)) (1 : ℤ) : B.HDiv k L)) = 1 →
  n • ((∑ i : Fin m, Finsupp.single (v i) (1 : ℤ) : B.HDiv κ F) - ∑ i : Fin m, Finsupp.single (up (rp (v i))) (1 : ℤ)) ∈ B.Prin κ F →
  ∀ i : Fin m, v i = up (rp (v i))

def DivisorClassLevelImplication : Prop := ReductionLevelClassProperty → PicardDivisibilityPointCriterion
def PicardDivisibilityImplication : Prop := FunctionFieldBaseChange₂ → ConstantReductionExists₂ → GenericConstantReduction → PicardDivisibilityPointCriterion → PDv
def BaseChangeImpliesFrobeniusBaseChange : Prop := FunctionFieldBaseChange₂ → FEx

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
