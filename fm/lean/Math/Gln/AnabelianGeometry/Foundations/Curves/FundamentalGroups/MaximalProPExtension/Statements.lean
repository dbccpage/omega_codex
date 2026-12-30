import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K

def ExistsPlaceAbove : Prop :=
  ∀ (p g : ℕ) (Om F E : Type) [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]
    (f : Om[X]) (C : KCurve Om F f), SmoothCurveCharZeroSetting E p g C →
    ∀ V : B.HPlace Om F, (S3Above (E := E) p V).Nonempty

def SimplyTransitiveOnPlacesAbove : Prop :=
  ∀ (p g : ℕ) (Om F E : Type) [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]
    (f : Om[X]) (C : KCurve Om F f), SmoothCurveCharZeroSetting E p g C →
    ∀ V : B.HPlace Om F, ∀ W₁ ∈ S3Above (E := E) p V, ∀ W₂ ∈ S3Above (E := E) p V,
      ∃! σ : MaximalProPGaloisGroup Om F E p, S3Push σ W₁ = W₂

def ProPCoverUnramified : Prop :=
  ∀ (p g : ℕ) (Om F E : Type) [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]
    (f : Om[X]) (C : KCurve Om F f), SmoothCurveCharZeroSetting E p g C →
    ∀ V : B.HPlace Om F, ∀ W ∈ S3Above (E := E) p V, ∀ a : S3M Om F E p,
      ∃ b : F, W.valuation a = W.valuation (algebraMap F (S3M Om F E p) b)

def KummerRootMemProPCover : Prop :=
  ∀ (p g : ℕ) (Om F E : Type) [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]
    (f : Om[X]) (C : KCurve Om F f), SmoothCurveCharZeroSetting E p g C →
    ∀ (k : ℕ) (h : F) (D : B.HDiv Om F), h ≠ 0 → B.IsDivOf Om F h ((p ^ k) • D) →
      ∀ w : E, w ^ (p ^ k) = algebraMap F E h → w ∈ S3M Om F E p

def KummerRootFixedIffPrincipal : Prop :=
  ∀ (p g : ℕ) (Om F E : Type) [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]
    (f : Om[X]) (C : KCurve Om F f), SmoothCurveCharZeroSetting E p g C →
    ∀ (k : ℕ) (h : F) (D : B.HDiv Om F) (w : S3M Om F E p), h ≠ 0 →
      B.IsDivOf Om F h ((p ^ k) • D) → w ^ (p ^ k) = algebraMap F (S3M Om F E p) h →
      ((∀ σ : MaximalProPGaloisGroup Om F E p, σ w = w) ↔ D ∈ B.Prin Om F)

def EveryCharacterIsKummerCharacter : Prop :=
  ∀ (p g : ℕ) (Om F E : Type) [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]
    (f : Om[X]) (C : KCurve Om F f), SmoothCurveCharZeroSetting E p g C →
    ∀ (k : ℕ) (ζ : Om), IsPrimitiveRoot ζ (p ^ k) →
    ∀ φ : MaximalProPGaloisGroup Om F E p →* Multiplicative (ZMod (p ^ k)),
      IsOpen (φ.ker : Set (MaximalProPGaloisGroup Om F E p)) →
      ∃ (h : F) (D : B.HDiv Om F) (w : S3M Om F E p), h ≠ 0 ∧
        B.IsDivOf Om F h ((p ^ k) • D) ∧ w ^ (p ^ k) = algebraMap F (S3M Om F E p) h ∧
        ∀ σ : MaximalProPGaloisGroup Om F E p, σ w =
          algebraMap F (S3M Om F E p) (algebraMap Om F (ζ ^ (Multiplicative.toAdd (φ σ)).val)) * w

def ProPSurfaceGroupPresentation : Prop :=
  ∀ (p g : ℕ) (Om F E : Type) [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]
    (f : Om[X]) (C : KCurve Om F f), SmoothCurveCharZeroSetting E p g C →
    Cardinal.mk Om ≤ Cardinal.continuum →
    ∃ x : Fin g × Bool → MaximalProPGaloisGroup Om F E p, IsPresented p (MaximalProPGaloisGroup Om F E p) x {surfaceWord g}

def ExistsSectionThroughPlace : Prop :=
  ∀ (p g : ℕ) (L Om F E : Type) [Field L] [Field Om] [Algebra L Om] [Field F] [Field E]
    [Algebra Om F] [Algebra F E] (fL : L[X]) (C : KCurve Om F (fL.map (algebraMap L Om))),
    SmoothCurveCharZeroSetting E p g C → Algebra.IsAlgebraic L Om →
    ∀ (a b : L) (V : B.HPlace Om F), C.IsFirstChartPoint V (algebraMap L Om a) (algebraMap L Om b) →
    ∀ W ∈ S3Above (E := E) p V,
      ∃ s : (Om ≃ₐ[L] Om) →* (S3M Om F E p ≃+* S3M Om F E p),
        ∀ γ, S3Lifts C p γ.toRingEquiv (s γ) ∧ S3Fixes (s γ) W

def SectionThroughPlaceUnique : Prop :=
  ∀ (p g : ℕ) (Om F E : Type) [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]
    (f : Om[X]) (C : KCurve Om F f), SmoothCurveCharZeroSetting E p g C →
    ∀ (V : B.HPlace Om F) (W : ValuationSubring (S3M Om F E p)), W ∈ S3Above (E := E) p V →
    ∀ (τ : Om ≃+* Om) (s₁ s₂ : S3M Om F E p ≃+* S3M Om F E p),
      S3Lifts C p τ s₁ → S3Lifts C p τ s₂ → S3Fixes s₁ W → S3Fixes s₂ W → s₁ = s₂

def SectionsAbovePointConjugate : Prop :=
  ∀ (p g : ℕ) (L Om F E : Type) [Field L] [Field Om] [Algebra L Om] [Field F] [Field E]
    [Algebra Om F] [Algebra F E] (fL : L[X]) (C : KCurve Om F (fL.map (algebraMap L Om))),
    SmoothCurveCharZeroSetting E p g C →
    ∀ (V : B.HPlace Om F), ∀ W₁ ∈ S3Above (E := E) p V, ∀ W₂ ∈ S3Above (E := E) p V,
    ∀ s₁ s₂ : (Om ≃ₐ[L] Om) →* (S3M Om F E p ≃+* S3M Om F E p),
      (∀ γ, S3Lifts C p γ.toRingEquiv (s₁ γ) ∧ S3Fixes (s₁ γ) W₁) →
      (∀ γ, S3Lifts C p γ.toRingEquiv (s₂ γ) ∧ S3Fixes (s₂ γ) W₂) →
      ∃ φ : MaximalProPGaloisGroup Om F E p, ∀ γ a, s₂ γ a = φ (s₁ γ (φ.symm a))

end K
end PadicSections

end
