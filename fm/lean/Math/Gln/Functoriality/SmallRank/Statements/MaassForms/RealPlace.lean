import Gln.Functoriality.SmallRank.Statements.MaassForms.GL2Hypotheses
open NumberField UpperHalfPlane Matrix MeasureTheory
open scoped MatrixGroups ContDiff
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics
def WeakEig (lam : ℂ) (c : ℍ → ℂ) : Prop := ∀ η : ℂ → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
  tsupport η ⊆ {w | 0 < w.im} → -∫ w, c (ofComplex w) * Laplacian.laplacian η w =
    lam * ∫ w, c (ofComplex w) * (η w / (w.im : ℂ) ^ 2)
section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
structure HilbertCompletionVector (ρ : CuspFin F S0 (Fin 2)) where
  Λ : ρ.ρ →ₗ⋆[ℂ] ℂ
  bd : ∃ C : NNReal, ∀ ψ : ρ.ρ, ‖Λ ψ‖ₑ ≤ C * eLpNorm ψ.1 2 (ρ.m.μ.restrict ρ.m.D)
def HilbertCompletionVector.co {ρ : CuspFin F S0 (Fin 2)} (x : HilbertCompletionVector ρ) (ψ : ρ.ρ) (y : AdelicGL2NormOne F S0) : ℂ :=
  x.Λ ⟨rt y⁻¹ ψ.1, ρ.cusp.1.2.1 _ _ ψ.2⟩
def HilbertCompletionVector.IsWeightZeroVector {ρ : CuspFin F S0 (Fin 2)} (x : HilbertCompletionVector ρ) (lam : ℂ) : Prop := ∀ ψ : ρ.ρ, ∃ c : ℍ → ℂ,
  Continuous c ∧ WeakEig lam c ∧ ∀ h y, IsRealPlaceLift h y → x.co ψ y = c (h • UpperHalfPlane.I)
variable (F S0) in
def GL2QuotientFiniteVolume : Prop := ∀ m : GeneralLinearMeasureData F S0 (Fin 2), m.μ m.D < ⊤
end
open SymmetricPowerDeduction SymmetricPowerDeduction.AutomorphicData in
def RealVec {W : AutomorphicData} (D : AutomorphicComparison.AutomorphicDictionary W) : Prop := ∀ (v₀ : TotallyRealFieldFinitePlace RatAsTotallyRealField) (ρ : CuspFin RatAsTotallyRealField.K {v₀} (Fin 2))
  (x : HilbertCompletionVector ρ) (lam : ℂ) (w : TotallyRealFieldInfinitePlace RatAsTotallyRealField), x.Λ ≠ 0 → x.IsWeightZeroVector lam → ∃ (ε ε' : Bool) (s₁ s₂ : ℂ),
    toRealWeilRep (reP (W.par ((D.cusp RatAsTotallyRealField v₀).cusp ρ 0)) w) = ({(ε, s₁), (ε', s₂)}, 0) ∧
    lam = 1 / 4 - ((s₁ - s₂) / 2) ^ 2
def RealDictionaryOfVector : Prop := ∀ (W : SymmetricPowerDeduction.AutomorphicData) (D : AutomorphicComparison.AutomorphicDictionary W), (∀ v₀, GL2QuotientFiniteVolume RatAsTotallyRealField.K {v₀}) → RealVec D →
  RealPlaceDictionary D
end MaassForm
