import Mathlib
noncomputable section
namespace ProPGrothendieck.AffinoidCountableDescent
open Function Set
section
variable (C : Type) [NormedField C] [IsUltrametricDist C]
abbrev TateAlgebraOneVar : Type := PowerSeries.IsRestricted.subring (R := C) 1
abbrev TateFractionField : Type := FractionRing (TateAlgebraOneVar C)
def IntegralTateSubring : Subring (TateAlgebraOneVar C) := .closure {f | ∀ n, ‖PowerSeries.coeff n f.1‖ ≤ 1}
variable (Ω : Type) [Field Ω] [Algebra (TateFractionField C) Ω]
def ja : TateAlgebraOneVar C →+* Ω := (algebraMap (TateFractionField C) Ω).comp (algebraMap _ _)
def co : C →+* Ω := (ja C Ω).comp (PowerSeries.C.codRestrict _ fun c => PowerSeries.isRestricted_C 1 c)
variable {Ω}
def IsSpectralNormLeOne (x : Ω) : Prop := ((ja C Ω).comp (IntegralTateSubring C).subtype).IsIntegralElem x
variable (Ω) (F : Type) [Field F] [Algebra F Ω]
def HasNoInertiaAtPoints : Prop := ∀ V : ValuationSubring Ω, (∀ f, ja C Ω f ∈ V) → ∀ g : Ω ≃ₐ[F] Ω, (∀ x ∈ V, V.valuation (g x - x) < 1) → g = 1
variable {Ω}
structure IsUniversalAffinoidCovering (F : IntermediateField (TateFractionField C) Ω) : Prop where
  fd : FiniteDimensional (TateFractionField C) F
  sp : Algebra.IsSeparable (TateFractionField C) F
  ga : IsGalois F Ω
  nr : HasNoInertiaAtPoints C Ω F
  mx : ∀ (M : Type) [Field M] [Algebra (TateFractionField C) M] [Algebra F M] [IsScalarTower (TateFractionField C) F M] [FiniteDimensional F M] [IsGalois F M], HasNoInertiaAtPoints C M F → Nonempty (M →ₐ[F] Ω)
variable (C' : Type) [NormedField C'] [IsUltrametricDist C'] {Ω' : Type} [Field Ω'] [Algebra (TateFractionField C') Ω']
def IsSpectrallyContinuous (θ : Ω → Ω') : Prop := ∀ c' ≠ 0, ∃ c ≠ 0, ∀ x, IsSpectralNormLeOne C x → IsSpectralNormLeOne C' (θ (co C Ω c * x) / co C' Ω' c')
end
def ForAllClosedCompleteFields (T : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C], Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C], ‖(p : C)‖ < 1 → T p C
def ForAllTateExtensions (T : ∀ (_ : ℕ) (C : Type) [NormedField C] [IsUltrametricDist C] (Ω : Type) [Field Ω] [Algebra (TateFractionField C) Ω], IntermediateField (TateFractionField C) Ω → Prop) : Prop :=
  ForAllClosedCompleteFields fun p _ C _ _ => ∀ (Ω : Type) [Field Ω] [Algebra (TateFractionField C) Ω] F, IsUniversalAffinoidCovering C F → T p C Ω F
def AffinoidIsomorphismTheorem : Prop := ForAllTateExtensions fun _ C _ _ Ω _ _ F => ForAllTateExtensions fun _ C' _ _ Ω' _ _ F' => ∀ α : (Ω ≃ₐ[F] Ω) ≃ₜ* (Ω' ≃ₐ[F'] Ω'),
  (∃! θ : Ω ≃+* Ω', IsSpectrallyContinuous C C' θ ∧ ∀ g x, θ (g x) = α g (θ x)) ∧ ∀ θ : Ω ≃+* Ω', IsSpectrallyContinuous C C' θ → (∀ g x, θ (g x) = α g (θ x)) →
    (∀ x, (IsSpectralNormLeOne C' (θ x) ↔ IsSpectralNormLeOne C x) ∧ (θ x ∈ F' ↔ x ∈ F)) ∧ θ '' range (co C Ω) = range (co C' Ω')
def AffinoidCurvesExist : Prop := (ForAllClosedCompleteFields fun _ _ C _ _ => ∀ (E : Type) [Field E] [Algebra (TateFractionField C) E] [FiniteDimensional (TateFractionField C) E] [Algebra.IsSeparable (TateFractionField C) E],
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra (TateFractionField C) Ω) (F : IntermediateField (TateFractionField C) Ω), IsUniversalAffinoidCovering C F ∧ Nonempty (E ≃ₐ[TateFractionField C] F)) ∧
  ∀ q : ℕ, q.Prime → (¬ ForAllClosedCompleteFields fun p _ C _ _ => p = q → (p : C) = 0) ∧ ¬ ForAllClosedCompleteFields fun p _ C _ _ => p = q → (p : C) ≠ 0
end ProPGrothendieck.AffinoidCountableDescent
