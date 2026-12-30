import Gln.AnabelianGeometry.ReciprocityLaw.ComplementsStatement
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open CategoryTheory Limits AlgebraicGeometry AnabelianReciprocityLaw

variable {K : Type} [Field K]

def baseChange (C : SmoothCurve K) (L : Type) [Field L] [Algebra K L] : SmoothCurve L where
  X := .mk (pullback.snd C.X.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))))
  smooth := (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback (.of_hasPullback _ _) C.smooth
  separated := MorphismProperty.of_isPullback (.of_hasPullback _ _) C.separated
  quasiCompact := MorphismProperty.of_isPullback (.of_hasPullback _ _) C.quasiCompact
  connected := MorphismProperty.of_isPullback (.of_hasPullback _ _) C.connected

def AddsRationalPoints {C : SmoothCurve K} (P : C.Completion) : Prop :=
  ∀ x ∉ Set.range fun x : SectionsAndComplements.GeomPoint C.X => x ≫ P.j, ∃ y : SectionsAndComplements.RatPoint P.curve.X, y.geometricPoint₂ = x

def GivesParameter (C : SmoothCurve K) (g n : ℕ) : Prop :=
  ∀ (X : Extension K) (θ : algebraicClosure ℚ ℂ →+* AlgebraicClosure K), X.Identification C →
    ∃ ρ : GaloisGroup K →ₜ* Out (ProSurface g n), IsOuterAction X ρ ∧ IsParameter θ ρ

structure GivenCurve (C : SmoothCurve K) : Prop where
  completion : Nonempty (SectionsAndComplements.GeomPoint C.X) ∧ ∃ (P : C.Completion) (g n : ℕ), P.HasType g n
  extension : ∀ ξ : SectionsAndComplements.GeomPoint C.X, ∃ (X : Extension K) (I : X.Identification C), I.ξ = ξ
  type : ∀ (X : Extension K) (P : C.Completion) (g n : ℕ), X.Identification C →
    (X.HasType g n ↔ P.HasType g n)
  hyperbolic : ∀ (X : Extension K) (P : C.Completion) (g n : ℕ), X.Identification C → P.HasType g n →
    (X.IsHyperbolic ↔ 2 < 2 * g + n)
  rational : ∀ (X : Extension K) (P : C.Completion), X.Identification C → AddsRationalPoints P →
    HasRationalCusps X
  parameter : ∀ (P : C.Completion) (g n : ℕ), P.HasType g n → 2 < 2 * g + n → AddsRationalPoints P →
    GivesParameter C g n
  proper : IsProper C.X.hom → ∃ g : ℕ, SectionsAndComplements.genus C.X = g ∧ (2 ≤ g → GivesParameter C g 0)
  finiteExtension : ∀ (P : C.Completion) (g n : ℕ), P.HasType g n →
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (P' : (baseChange C L).Completion), P'.HasType g n ∧ AddsRationalPoints P' ∧
      (2 < 2 * g + n → GivesParameter (baseChange C L) g n)

def CurvesAreParameters : Prop := ∀ (K : Type) [Field K] [CharZero K] (C : SmoothCurve K), GivenCurve C

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
