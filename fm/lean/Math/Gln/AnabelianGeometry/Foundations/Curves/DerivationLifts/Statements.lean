import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Statement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def DerivationEqZeroOfKillsParameter : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C, HasDerivationPBasis p Δ →
  ∀ (L : IntermediateField K Ω) (e : C.F → C.F), DerOn (C.FunctionSubfieldOver L) e →
    (∀ a ∈ L, e (algebraMap Ω C.F a) = 0) → e Δ.t₀ = 0 → ∀ f ∈ C.FunctionSubfieldOver L, e f = 0

def LiftWithPoleAtInfinityExists : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C, HasDerivationPBasis p Δ →
  ∀ (L : IntermediateField K Ω) (D : Ω → Ω), DerOn L.toSubfield D →
  ∃ (δ : C.F → C.F), ∃ x ∈ C.FunctionSubfieldOver L, IsDerivationLiftToFunctions C L D δ ∧ Δ.IsPolarPartOfDerivation L δ (Finsupp.single C.inf x)

def PolarPairingIndependentOfLift : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C, HasDerivationPBasis p Δ →
  ∀ (L : IntermediateField K Ω) (D : Ω → Ω), DerOn L.toSubfield D →
  ∃ ks : C.F → Ω, Δ.IsKodairaSpencerMap L D ks

def LiftsDifferByParameterDerivation : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C, HasDerivationPBasis p Δ →
  ∀ (L : IntermediateField K Ω) (D : Ω → Ω), DerOn L.toSubfield D →
  ∀ δ δ' : C.F → C.F, IsDerivationLiftToFunctions C L D δ → IsDerivationLiftToFunctions C L D δ' →
    ∀ f ∈ C.FunctionSubfieldOver L, δ' f - δ f = (δ' Δ.t₀ - δ Δ.t₀) * Δ.dr f

def RegularOfRegularOnParameter : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C, HasDerivationPBasis p Δ →
  ∀ (L : IntermediateField K Ω) (D : Ω → Ω), DerOn L.toSubfield D →
  ∀ (δ : C.F → C.F) (t : C.F) (V : C.CurvePlace₂) (a : Ω), IsDerivationLiftToFunctions C L D δ → t ∈ C.FunctionSubfieldOver L →
    B.IsUnif V (t - algebraMap Ω C.F a) → δ t ∈ V.1 → ∀ f ∈ C.FunctionSubfieldOver L, f ∈ V.1 → δ f ∈ V.1

def DerivationCoefficientsAtPoint : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C, HasDerivationPBasis p Δ →
  ∀ (L : IntermediateField K Ω) (D : Ω → Ω), DerOn L.toSubfield D →
  ∀ (δ : C.F → C.F) (V : C.CurvePlace₂) (τ : C.F) (j : ℤ), IsDerivationLiftToFunctions C L D δ → C.IsRationalPointOver L V → τ ∈ C.FunctionSubfieldOver L →
    B.IsUnif V τ → δ τ = 0 → ∀ f ∈ C.FunctionSubfieldOver L, C.cf V τ j (δ f) = D (C.cf V τ j f)

theorem kodairaSpencerStatement_of_clauses (h1 : LiftWithPoleAtInfinityExists) (h2 : PolarPairingIndependentOfLift) (h3 : LiftsDifferByParameterDerivation)
    (h4 : RegularOfRegularOnParameter) (h5 : DerivationCoefficientsAtPoint) (hDe2 : DerivationStatementTwo) : KodairaSpencerStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ L D hD
  have hd : HasDerivationPBasis p Δ := hDe2 p K k Ω hp hU C hC Δ
  exact ⟨h1 p K k Ω hp hU C hC Δ hd L D hD, h2 p K k Ω hp hU C hC Δ hd L D hD,
    h3 p K k Ω hp hU C hC Δ hd L D hD, h4 p K k Ω hp hU C hC Δ hd L D hD,
    h5 p K k Ω hp hU C hC Δ hd L D hD⟩

end PadicSections.G.Mv
