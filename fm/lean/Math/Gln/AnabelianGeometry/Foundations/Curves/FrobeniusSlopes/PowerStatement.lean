import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.BoundaryCoordinates

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes
open Polynomial FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂

def FrobeniusSlopesDef2 : Prop := ForallLineCoverData fun O k R E W Z _ _ _ _ _ _ _ _ _ Λ c => ∃ C : ℕ, Cu.HasPoleBoundsOnCover Λ c ∅ 0 0 1 ∧
  (∀ (β β' : Finset k) (e e' d d' : ℕ) (x y : W), Cu.HasPoleBoundsOnCover Λ c β e d x → Cu.HasPoleBoundsOnCover Λ c β' e' d' y → Cu.HasPoleBoundsOnCover Λ c (β ∪ β') (e + e' + C) (d + d' + C) (x * y)) ∧
  (∀ (β : Finset k) (e d : ℕ) (x : W), Cu.HasPoleBoundsOnCover Λ c β e d x → Cu.HasPoleBoundsOnCover Λ c (β ∪ c.β) (e + C) (d + C) (c.δ x)) ∧
  ∀ (β : Finset k) (e d J : ℕ) (x : W), Cu.HasPoleBoundsOnCover Λ c β e d x → ∃ β' : Finset k, Cu.HasPoleBoundsOnCover Λ c β' (C * (Λ.p ^ Λ.f) ^ J * (e + 1)) (C * (Λ.p ^ Λ.f) ^ J * (d + 1)) (c.F^[J] x)
def FrobeniusSlopesDef1 : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L], PadicSections.B.IsFunField k L → (∀ x : PadicSections.B.HPlace k L, ∃ u, PadicSections.B.IsUnif x u) ∧
  (∀ f : L, f ≠ 0 → ∃ D, PadicSections.B.IsDivOf k L f D) ∧ ∀ D : PadicSections.B.HDiv k L, FiniteDimensional k (PadicSections.B.LSp D)
def FrobeniusSlopesDef3 : Prop := FunctionFieldLFunctionRoots₂.ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ _ => ∀ (p f n : ℕ) (ka' K' : Type) [Field ka'] [Field K'] [Algebra ka' K'] [Algebra ka' k] [Algebra K' L] (c' : GeometricCurveData ka' K' k L),
  0 < n → Nat.card ka = p ^ f → Nat.card ka' = p ^ (f * n) → PadicSections.B.IsFunField ka' K' →
  (∀ a : ka', algebraMap K' L (algebraMap ka' K' a) = algebraMap k L (algebraMap ka' k a)) → Subfield.closure (Set.range (algebraMap K' L) ∪ Set.range (algebraMap k L)) = ⊤ →
  (∀ a : K', c.φ^[n] (algebraMap K' L a) = algebraMap K' L a ^ Nat.card ka') → (∀ x, (c'.bl x).1 = x.1.comap (algebraMap K' L)) → (∀ a : K, algebraMap K L a ∈ (algebraMap K' L).range) →
  ∀ (s : K') (D : PadicSections.B.HDiv ka' K'), s ≠ 0 → PadicSections.B.IsDivOf ka' K' s D → ∀ (x : PadicSections.B.HPlace k L) (u : L), PadicSections.B.IsUnif x u →
    x.1.valuation (algebraMap K' L s) = x.1.valuation u ^ D (c'.bl x)

end FrobeniusSlopes
end G
end PadicSections
