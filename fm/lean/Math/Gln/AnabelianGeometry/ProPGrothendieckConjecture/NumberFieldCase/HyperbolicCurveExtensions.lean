import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.WeightVectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.UnramifiedQuotientStatement

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂
open NumberField ProPGrothendieck.MeasureValuedCocycles
def ForallHyperbolicCurveExtension (T : Prop → Prop → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K L Ω Ω' E : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field Ω'] [CharZero Ω'] [IsAlgClosed Ω']
    [Algebra K (algebraicClosure ℚ Ω)] [Algebra L (algebraicClosure ℚ Ω')] (F : IntermediateField ℚ Ω) [Algebra.IsAlgebraic F Ω] (F' : IntermediateField ℚ Ω') [Algebra.IsAlgebraic F' Ω']
    (C' : Set (ValuationSubring F')) (A : Finset Ω) (M : IntermediateField L (algebraicClosure ℚ Ω')) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (φ : (Ω ≃ₐ[F] Ω) →* E) (j : (Ω' ≃ₐ[F'] Ω') →* E) (π : E →* (M ≃ₐ[L] M)) (h : (algebraicClosure ℚ Ω ≃ₐ[K] algebraicClosure ℚ Ω) →* (M ≃ₐ[L] M)) (lg : ℂ_[p] → ℂ_[p]),
  T (p ≠ 2 ∧ p ∈ P ∧ IsGalois L M ∧ IsCharacterClosedField p M ∧ (IsNormalOverRealSubfield M ∨ P3 p M) ∧ F = IntermediateField.adjoin ℚ A ∧ (∀ z : algebraicClosure ℚ Ω, z.1 ∈ F ↔ z ∈ Set.range (algebraMap K _)) ∧
      F'.FG ∧ Algebra.trdeg ℚ F' = 1 ∧ C'.Finite ∧ (∀ z : algebraicClosure ℚ Ω', z.1 ∈ F' ↔ z ∈ Set.range (algebraMap L _)) ∧ Continuous j ∧ Function.Surjective j ∧
      j.ker ⊓ Ge F' = (NuS F' C' P).map (Ge F').subtype ∧ π.ker = (Ge F').map j ∧ (∀ t (m : M), (π (j t) m).1.1 = t m.1.1) ∧ (∃ x y : Ge F', x * y * x⁻¹ * y⁻¹ ∉ NuS F' C' {p}) ∧
      Continuous φ ∧ ((Ge F).map φ).relIndex π.ker ≠ 0 ∧ (∀ V : ValuationSubring Ω, (∀ c, algebraMap ℚ Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[F] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1) ∧
      Continuous h ∧ (∀ (s : Ω ≃ₐ[F] Ω) x, (∀ z, (x z).1 = s z.1) → h x = π (φ s)) ∧ IsPadicLogOnNormOne lg ∧ (HasNoNewWeight h lg ∨ Lc p h))
    (KummerCharacters₂.LogarithmMatrixZeroBlockBound p → ∃! f : F' →+* F, ∃ θ : Ω' →+* Ω, (∀ z : F', θ z = f z) ∧ ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s)
def OpenHomFromFieldMap : Prop := ForallHyperbolicCurveExtension fun a b => a → b
def HyperbolicCurveExtensionExists : Prop := ¬ ForallHyperbolicCurveExtension fun a _ => ¬ a
end ProPGrothendieck.NumberFieldCase₂
