import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.DerivationStatements
set_option autoImplicit false
open scoped BigOperators
noncomputable section
namespace ArtinGalois.FA
open MvPowerSeries
def SpQ (O : Type) [CommRing O] [IsLocalRing O] (m f : ℕ) [NeZero f] (q : Ideal (B0 O m f)) : Prop :=
  ∃ J : Set (Fin m), q = RingHom.ker (diag O m f) ⊔ (IsLocalRing.maximalIdeal O).map (C : O →+* B0 O m f) ⊔
    Ideal.span ((fun i => (X (i, 0) : B0 O m f)) '' J)
def TwistedTraceLemmaSpecialPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
    (m f : ℕ) [NeZero f] (q : Ideal (B0 O m f)) [q.IsPrime], RingHom.ker (diag O m f) ≤ q → SpQ O m f q →
  ∀ (γB : BB O m f q ≃+* BB O m f q), (∀ x, γB (toB O m f q x) = toB O m f q (cyclicVariableShift O m f x)) →
  ∀ (𝕂 : Type) [Field 𝕂] [IsAlgClosed 𝕂] [Algebra (LocalizedBaseQuotient O m f q) 𝕂] [FaithfulSMul (LocalizedBaseQuotient O m f q) 𝕂]
    [Algebra.IsAlgebraic (LocalizedBaseQuotient O m f q) 𝕂]
    (D : Fin m → Derivation ℤ 𝕂 𝕂),
    (∀ i (z : LocalizedBaseQuotient O m f q), D i (algebraMap _ 𝕂 z) ∈ (algebraMap (LocalizedBaseQuotient O m f q) 𝕂).range) →
    (∀ i (x x' : B0 O m f), diag O m f x' = CompatibilityTheory.MvPowerSeries.pderiv O i (diag O m f x) →
      D i (algebraMap (LocalizedBaseQuotient O m f q) 𝕂 (Ideal.Quotient.mk _ (toB O m f q x))) =
        algebraMap (LocalizedBaseQuotient O m f q) 𝕂 (Ideal.Quotient.mk _ (toB O m f q x'))) →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra (BB O m f q) 𝒜] [Module.Finite (BB O m f q) 𝒜]
    (γ : 𝒜 ≃+* 𝒜), (∀ x, γ (algebraMap _ 𝒜 x) = algebraMap _ 𝒜 (γB x)) →
    (∀ (Q : Ideal 𝒜) [Q.IsPrime], Q.comap (algebraMap (BB O m f q) 𝒜) = LocalizedDiagonalIdeal₂ O m f q →
      Algebra.IsEtaleAt (BB O m f q) Q) →
  ∀ (j : ℕ) (a : Fin j → 𝒜), (∀ k, γ (a k) = a k) → ∀ (c : 𝒜) (i : Fin j → Fin m),
    let Φ : Set (𝒜 →+* 𝕂) := {y | (∀ x, y (algebraMap _ 𝒜 x) =
        algebraMap (LocalizedBaseQuotient O m f q) 𝕂 (Ideal.Quotient.mk _ x)) ∧ ∀ x, y (γ x) = y x}
    Φ.Finite ∧ ∃ z : LocalizedBaseQuotient O m f q,
      ∑ᶠ y ∈ Φ, y c * Matrix.det (Matrix.of fun k l => D (i l) (y (a k))) =
        (f : 𝕂) ^ j * algebraMap (LocalizedBaseQuotient O m f q) 𝕂 z

def TwistedTraceHypothesesSpecialPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
    (m f : ℕ) [NeZero f] (q : Ideal (B0 O m f)) [q.IsPrime], RingHom.ker (diag O m f) ≤ q → SpQ O m f q →
    IsRegularLocalRing (BB O m f q) ∧ IsRegularLocalRing (LocalizedBaseQuotient O m f q) ∧ IsDomain (LocalizedBaseQuotient O m f q) ∧
    CharZero (LocalizedBaseQuotient O m f q) ∧
    (∃! γB : BB O m f q ≃+* BB O m f q, ∀ x, γB (toB O m f q x) = toB O m f q (cyclicVariableShift O m f x)) ∧
    ∀ i, ∃! D : Derivation ℤ (LocalizedBaseQuotient O m f q) (LocalizedBaseQuotient O m f q), ∀ (x x' : B0 O m f),
      diag O m f x' = CompatibilityTheory.MvPowerSeries.pderiv O i (diag O m f x) →
      D (Ideal.Quotient.mk _ (toB O m f q x)) = Ideal.Quotient.mk _ (toB O m f q x')

def SpecialPrimeTwistedTraceOfAbstract : Prop := TwistedTraceHypothesesSpecialPrime → AbstractTwistedTraceLemma → TwistedTraceLemmaSpecialPrime
end ArtinGalois.FA
