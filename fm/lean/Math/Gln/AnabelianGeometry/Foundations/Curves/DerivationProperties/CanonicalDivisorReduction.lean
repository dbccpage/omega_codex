import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.UniformizerValuation
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.DiscretePlaces
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.PBasis
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.NotPower
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.ExpansionDerivative

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def CanonicalDivisorDefinedOver : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ L : IntermediateField K Ω, Δ.K₀ ∈ RationallySpannedDivisors C L

def DerivationPreservesFunctionsOver : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ L : IntermediateField K Ω, ∀ f ∈ C.FunctionSubfieldOver L, Δ.dr f ∈ C.FunctionSubfieldOver L

theorem derivationRationality_glue (hGl : CanonicalDivisorDefinedOver) (hFL : DerivationPreservesFunctionsOver) : DerivationStatementTwo := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hM Δ
  haveI := UniformizerNotPthPower.charP hU C
  haveI : Fact p.Prime := ⟨hp⟩
  have hPb : ∀ τ : C.F, Δ.dr τ ≠ 0 → ∀ f : C.F, ∃! a : Fin p → C.F, f = ∑ i, a i ^ p * τ ^ (i : ℕ) :=
    fun τ hτ => pBasisOfNotPthPower_holds p K k Ω hp hU C hM τ (DerivationNotPthPower.not_pow (p := p) Δ.dr hτ)
  have hPb0 := hPb Δ.t₀ (by rw [Δ.h₁]; exact one_ne_zero)
  refine ⟨fun f => DerivationNotPthPower.clause1 Δ.dr Δ.h₁ hPb0 f, hPb, ?_, fun L => ⟨hGl p K k Ω hp hU C hM Δ L,
    hFL p K k Ω hp hU C hM Δ L⟩⟩
  intro V τ j f hτ
  have hPbU : ∀ f : C.F, ∃! a : Fin p → C.F, f = ∑ i, a i ^ p * τ ^ (i : ℕ) :=
    pBasisOfNotPthPower_holds p K k Ω hp hU C hM τ (UniformizerNotPthPower.unif_not_pow hp V τ hτ)
  have hne : Δ.dr τ ≠ 0 := DerivationTermValuation.derivation_ne_zero_of_pBasis Δ.dr hPbU Δ.h₁
  have hreg : ∀ u ∈ V.1, Δ.dr u / Δ.dr τ ∈ V.1 :=
    DerivationRegularUniformizer.reg hp V hτ (placesDiscrete_holds p K k Ω hp hU C hM V τ hτ) hPbU Δ.dr hne
  obtain ⟨hE, -, -, -⟩ := laurentExpansion_Cf_holds p K k Ω hp hU C hM V τ hτ
  have h1 := ExpansionDerivativeCoeff.exp_der (ExpansionDerivativeCoeff.isExp_coeff (hE f)) Δ.dr hτ hne hreg
  rw [ExpansionDerivativeCoeff.coeff_eq_of_isExp (hE _) h1 (j + 1)]
  simp

end PadicSections.G
