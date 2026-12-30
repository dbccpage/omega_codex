import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.ValuationReduction

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def FEx : Prop := ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c g _ => ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [Algebra k κ], ∃ (F : Type) (_ : Field F) (_ : Algebra κ F) (_ : Algebra L F) (φ : F →ₐ[κ] F)
  (fr : B.HPlace κ F ≃ B.HPlace κ F) (up : B.HPlace k L → B.HPlace κ F), B.IsFunField κ F ∧ B.IsGenus κ F g ∧ (∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a)) ∧
    Subfield.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) = ⊤ ∧ (∀ f, φ (algebraMap L F f) = algebraMap L F (c.φ f)) ∧ (∀ x, (fr x).1 = x.1.comap (φ : F →+* F)) ∧
    (∀ f x, f ≠ 0 → dvF κ (φ f) x = Nat.card ka * dvF κ f (fr x)) ∧ (∀ x, (up x).1.comap (algebraMap L F) = x.1) ∧ (∀ f : L, f ≠ 0 → dvF κ (algebraMap L F f) = Finsupp.mapDomain up (dvF k f)) ∧
    ∀ e : L →ₐ[k] κ, ∃ θ : B.HPlace κ F, ∀ f, algebraMap L F f ∈ θ.1 ∧ vl θ (algebraMap L F f) = e f
def PDv : Prop := ∀ (κ F : Type) [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] (n : ℕ), B.IsFunField κ F → (n : κ) ≠ 0 → ∀ x : B.PicardZero κ F, ∃ y, n • y = x
def J1a : Prop := ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ _ => ∃ P : Polynomial ℤ, P.eval 1 = Nat.card (B.PicardZero ka K) ∧ ∀ E E' : B.HDiv k L, E.deg = 0 →
  (∀ x, E' x = P.sum fun i a => a * (Nat.card ka : ℤ) ^ i * E (c.fr^[i] x)) → ∃ n : ℕ, ringChar ka ^ n • E' ∈ B.Prin k L
def J4c : Prop := ForAllGeometricCurves fun ka _ k L _ _ _ _ _ _ _ _ c _ _ => ∃ (r : ℕ) (S : Finset (B.HDiv k L)), 2 ≤ r ∧ ∀ (E : B.HDiv k L) (j n : ℕ), (∀ x, E (c.fr^[r ^ j] x) = E x) →
  ringChar ka ^ n • E ∈ B.Prin k L → ∃ E' ∈ S, E - E' ∈ B.Prin k L
def FrobeniusExtensionReductionFirst : Prop := FEx → ConstantReductionExists₂ → GenericConstantReduction → J1a → J4c → J1
def FrobeniusExtensionReductionSecond : Prop := FEx → PDv → ValuationReductionSecond

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
