import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AutomorphicForm.TwistedOrbitalIntegral
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_IsDedekindDomain_HeightOneSpectrum_natCard_adicCompletionIntegers_quot_span_eq_absNorm

set_option autoImplicit false

open NumberField IsDedekindDomain

theorem solution
    (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (ϖ : v.adicCompletionIntegers K)
    (hϖ : Valued.v (ϖ : v.adicCompletion K) = Multiplicative.ofAdd (-1 : ℤ)) :
    Nat.card (v.adicCompletionIntegers K ⧸ Ideal.span ({ϖ} : Set (v.adicCompletionIntegers K))) =
      Ideal.absNorm v.asIdeal := by
  classical

  have hmax : IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) =
      Ideal.span ({ϖ} : Set (v.adicCompletionIntegers K)) :=
    IsDedekindDomain.HeightOneSpectrum.adicCompletion.maximalIdeal_eq_span_uniformizer K v hϖ

  have e : (𝓞 K ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    IsDedekindDomain.HeightOneSpectrum.ResidueFieldEquivCompletionResidueField K v
  have e' : (v.adicCompletionIntegers K ⧸ Ideal.span ({ϖ} : Set (v.adicCompletionIntegers K))) ≃+*
      IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    Ideal.quotEquivOfEq hmax.symm
  rw [Nat.card_congr (e'.toEquiv.trans e.toEquiv.symm), Ideal.absNorm_apply, Submodule.cardQuot_apply]
end S_IsDedekindDomain_HeightOneSpectrum_natCard_adicCompletionIntegers_quot_span_eq_absNorm
end FermatProofs
end
section

set_option autoImplicit false

open NumberField IsDedekindDomain

theorem IsDedekindDomain.HeightOneSpectrum.natCard_adicCompletionIntegers_quot_span_eq_absNorm
    (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (ϖ : v.adicCompletionIntegers K)
    (hϖ : Valued.v (ϖ : v.adicCompletion K) = Multiplicative.ofAdd (-1 : ℤ)) :
    Nat.card (v.adicCompletionIntegers K ⧸ Ideal.span ({ϖ} : Set (v.adicCompletionIntegers K))) =
      Ideal.absNorm v.asIdeal := by p2m_exact_reverting @_root_.FermatProofs.S_IsDedekindDomain_HeightOneSpectrum_natCard_adicCompletionIntegers_quot_span_eq_absNorm.solution
end
