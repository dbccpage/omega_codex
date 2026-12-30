import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.Defs
import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K

section Loc
variable {L Om : Type} [Field L] [Field Om] [Algebra L Om]

def ConstantsDecompositionGroup (O : ValuationSubring Om) : Set (Om ≃ₐ[L] Om) := {γ | ∀ c, γ c ∈ O ↔ c ∈ O}

def ConstantsInertiaGroup (O : ValuationSubring Om) : Set (Om ≃ₐ[L] Om) :=
  {γ | γ ∈ ConstantsDecompositionGroup O ∧ ∀ c ∈ O, O.valuation (γ c - c) < 1}

def S3SameRes (O : ValuationSubring Om) (g : ℕ) (a b a' b' : Om) : Prop :=
  (a ∈ O ∧ b ∈ O ∧ a' ∈ O ∧ b' ∈ O ∧ O.valuation (a - a') < 1 ∧ O.valuation (b - b') < 1) ∨
  (a ≠ 0 ∧ a' ≠ 0 ∧ a⁻¹ ∈ O ∧ b / a ^ (g + 1) ∈ O ∧ a'⁻¹ ∈ O ∧ b' / a' ^ (g + 1) ∈ O ∧
    O.valuation (a⁻¹ - a'⁻¹) < 1 ∧ O.valuation (b / a ^ (g + 1) - b' / a' ^ (g + 1)) < 1)

end Loc

def ActionThroughLifts : Prop :=
  ∀ (p g : ℕ) (L Om F E : Type) [Field L] [Field Om] [Algebra L Om] [Field F] [Field E]
    [Algebra Om F] [Algebra F E] (fL : L[X]) (C : KCurve Om F (fL.map (algebraMap L Om))),
    SmoothCurveCharZeroSetting E p g C →
    ∀ s₀ : (Om ≃ₐ[L] Om) →* (S3M Om F E p ≃+* S3M Om F E p),
      (∀ γ, S3Lifts C p γ.toRingEquiv (s₀ γ)) →
      ∃ α : (Om ≃ₐ[L] Om) →* MulAut (MaximalProPGaloisGroup Om F E p), S3ActBy s₀ α

def LiftFamiliesDifferByCocycle : Prop :=
  ∀ (p g : ℕ) (L Om F E : Type) [Field L] [Field Om] [Algebra L Om] [Field F] [Field E]
    [Algebra Om F] [Algebra F E] (fL : L[X]) (C : KCurve Om F (fL.map (algebraMap L Om))),
    SmoothCurveCharZeroSetting E p g C →
    ∀ (s₀ s : (Om ≃ₐ[L] Om) →* (S3M Om F E p ≃+* S3M Om F E p))
      (α : (Om ≃ₐ[L] Om) →* MulAut (MaximalProPGaloisGroup Om F E p)),
      (∀ γ, S3Lifts C p γ.toRingEquiv (s₀ γ)) → (∀ γ, S3Lifts C p γ.toRingEquiv (s γ)) →
      S3ActBy s₀ α → ∃ c : (Om ≃ₐ[L] Om) → MaximalProPGaloisGroup Om F E p, IsSectionCocycle s₀ s c ∧ IsCocycle α c

def InvolutionActsAsNegOne : Prop :=
  ∀ (p g : ℕ) (Om F E : Type) [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]
    (f : Om[X]) (C : KCurve Om F f), SmoothCurveCharZeroSetting E p g C →
    ∀ ι : S3M Om F E p ≃+* S3M Om F E p,
      (∀ c : Om, ι (algebraMap F (S3M Om F E p) (algebraMap Om F c)) =
        algebraMap F (S3M Om F E p) (algebraMap Om F c)) →
      ι (algebraMap F (S3M Om F E p) C.x) = algebraMap F (S3M Om F E p) C.x →
      ι (algebraMap F (S3M Om F E p) C.y) = -algebraMap F (S3M Om F E p) C.y →
    ∀ (k : ℕ) (φ : MaximalProPGaloisGroup Om F E p →* Multiplicative (ZMod (p ^ k))),
      IsOpen (φ.ker : Set (MaximalProPGaloisGroup Om F E p)) →
      ∀ σ τ : MaximalProPGaloisGroup Om F E p, (∀ a, τ a = ι (σ (ι.symm a))) → φ τ = (φ σ)⁻¹

def FrobeniusRelationOnCharacters : Prop :=
  ∀ (p g : ℕ) (L Om F E : Type) [Field L] [Field Om] [Algebra L Om] [Field F] [Field E]
    [Algebra Om F] [Algebra F E] (fL : L[X]) (C : KCurve Om F (fL.map (algebraMap L Om))),
    SmoothCurveCharZeroSetting E p g C → Algebra.IsAlgebraic L Om →
    ∀ (O : ValuationSubring Om) (fO : O[X]), O ≠ ⊤ →
      fO.map (algebraMap O Om) = fL.map (algebraMap L Om) → HasHyperellipticGoodReduction O fO g →
      IsUnit ((p : ℕ) : O) →
    ∀ (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
      (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O)))
      (γ : Om ≃ₐ[L] Om) (t : S3M Om F E p ≃+* S3M Om F E p) (a : ℤ) (l k : ℕ) (ζ : Om),
      γ ∈ ConstantsDecompositionGroup O → S3Lifts C p γ.toRingEquiv t → IsPrimitiveRoot ζ (p ^ k) → γ ζ = ζ ^ l →
      Nat.Coprime l p →
      (∃ (Fr : B.ConstantPreservingAut₃ (IsLocalRing.ResidueField O) Fb)
          (τb : IsLocalRing.ResidueField O ≃+* IsLocalRing.ResidueField O),
        Cb.Lifts τb Fr.σ ∧
        (∀ (c : O) (hc : γ (c : Om) ∈ O),
          τb (IsLocalRing.residue O c) = IsLocalRing.residue O ⟨γ c, hc⟩) ∧
        ∀ D ∈ B.DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb,
          (p ^ k) • D ∈ B.Prin (IsLocalRing.ResidueField O) Fb →
          B.HDiv.push Fr (B.HDiv.push Fr D) + a • B.HDiv.push Fr D + l • D ∈
            B.Prin (IsLocalRing.ResidueField O) Fb) →
    ∀ χ : MaximalProPGaloisGroup Om F E p →* Multiplicative (ZMod (p ^ k)),
      IsOpen (χ.ker : Set (MaximalProPGaloisGroup Om F E p)) →
    ∀ σ σ₁ σ₂ : MaximalProPGaloisGroup Om F E p, (∀ x, σ₁ x = t (σ (t.symm x))) →
      (∀ x, σ₂ x = t (σ₁ (t.symm x))) →
      Multiplicative.toAdd (χ σ₂) + (a : ZMod (p ^ k)) * Multiplicative.toAdd (χ σ₁) +
        (l : ZMod (p ^ k)) * Multiplicative.toAdd (χ σ) = 0

def InertiaActionAtGoodReduction : Prop :=
  ∀ (p g : ℕ) (L Om F E : Type) [Field L] [NumberField L] [Field Om] [Algebra L Om] [Field F]
    [Field E] [Algebra Om F] [Algebra F E] (fL : L[X])
    (C : KCurve Om F (fL.map (algebraMap L Om))), SmoothCurveCharZeroSetting E p g C → Algebra.IsAlgebraic L Om →
    ∀ (O : ValuationSubring Om) (fO : O[X]), O ≠ ⊤ →
      fO.map (algebraMap O Om) = fL.map (algebraMap L Om) → HasHyperellipticGoodReduction O fO g →
      IsUnit ((6 * p : ℕ) : O) →
    ∀ (V V' : B.HPlace Om F) (a b a' b' : L),
      C.IsFirstChartPoint V (algebraMap L Om a) (algebraMap L Om b) →
      C.IsFirstChartPoint V' (algebraMap L Om a') (algebraMap L Om b') →
    ∀ W ∈ S3Above (E := E) p V, ∀ W' ∈ S3Above (E := E) p V',
    ∀ s s' : (Om ≃ₐ[L] Om) →* (S3M Om F E p ≃+* S3M Om F E p),
      IsSectionThroughPlace C p L s W → IsSectionThroughPlace C p L s' W' →
    ∀ γ ∈ ConstantsInertiaGroup (L := L) O,
      (∀ (φ : MaximalProPGaloisGroup Om F E p) x, s γ (φ x) = φ (s γ x)) ∧ s γ = s' γ

def SectionsConjugateOfSameResidue : Prop :=
  ∀ (p g : ℕ) (L Om F E : Type) [Field L] [NumberField L] [Field Om] [Algebra L Om] [Field F]
    [Field E] [Algebra Om F] [Algebra F E] (fL : L[X])
    (C : KCurve Om F (fL.map (algebraMap L Om))), SmoothCurveCharZeroSetting E p g C → Algebra.IsAlgebraic L Om →
    ∀ (O : ValuationSubring Om) (fO : O[X]), O ≠ ⊤ →
      fO.map (algebraMap O Om) = fL.map (algebraMap L Om) → HasHyperellipticGoodReduction O fO g →
      IsUnit ((6 * p : ℕ) : O) →
    ∀ (V V' : B.HPlace Om F) (a b a' b' : L),
      C.IsFirstChartPoint V (algebraMap L Om a) (algebraMap L Om b) →
      C.IsFirstChartPoint V' (algebraMap L Om a') (algebraMap L Om b') →
    ∀ W ∈ S3Above (E := E) p V, ∀ W' ∈ S3Above (E := E) p V',
    ∀ s s' : (Om ≃ₐ[L] Om) →* (S3M Om F E p ≃+* S3M Om F E p),
      IsSectionThroughPlace C p L s W → IsSectionThroughPlace C p L s' W' →
    S3SameRes O g (algebraMap L Om a) (algebraMap L Om b) (algebraMap L Om a')
      (algebraMap L Om b') →
    ∃ φ : MaximalProPGaloisGroup Om F E p, ∀ γ ∈ ConstantsDecompositionGroup (L := L) O, ∀ x, s' γ x = φ (s γ (φ.symm x))

def SectionActionContinuity : Prop :=
  ∀ (p g : ℕ) (L Om F E : Type) [Field L] [NumberField L] [Field Om] [Algebra L Om] [Field F]
    [Field E] [Algebra Om F] [Algebra F E] (fL : L[X])
    (C : KCurve Om F (fL.map (algebraMap L Om))), SmoothCurveCharZeroSetting E p g C → Algebra.IsAlgebraic L Om →
    ∀ (V V' : B.HPlace Om F) (a b a' b' : L),
      C.IsFirstChartPoint V (algebraMap L Om a) (algebraMap L Om b) →
      C.IsFirstChartPoint V' (algebraMap L Om a') (algebraMap L Om b') →
    ∀ W ∈ S3Above (E := E) p V, ∀ W' ∈ S3Above (E := E) p V',
    ∀ s s' : (Om ≃ₐ[L] Om) →* (S3M Om F E p ≃+* S3M Om F E p),
      IsSectionThroughPlace C p L s W → IsSectionThroughPlace C p L s' W' →
    ∀ (α : (Om ≃ₐ[L] Om) →* MulAut (MaximalProPGaloisGroup Om F E p)) (c : (Om ≃ₐ[L] Om) → MaximalProPGaloisGroup Om F E p),
      S3ActBy s α → IsSectionCocycle s s' c →
      (∀ γ, Continuous (α γ)) ∧
      ∀ U : Subgroup (MaximalProPGaloisGroup Om F E p), U.Normal → IsOpen (U : Set (MaximalProPGaloisGroup Om F E p)) →
        IsOpen {γ : Om ≃ₐ[L] Om | ∀ φ, φ⁻¹ * α γ φ ∈ U} ∧ IsOpen {γ | c γ ∈ U}

end K
end PadicSections

end
