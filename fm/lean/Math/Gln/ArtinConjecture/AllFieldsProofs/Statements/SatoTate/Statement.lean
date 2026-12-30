import Mathlib

set_option autoImplicit false

noncomputable section

open scoped NumberField Real
open IsDedekindDomain NumberField Filter Topology WeierstrassCurve

namespace ArtinAllFieldsProofs.ST

variable {K : Type} [Field K] [NumberField K]

def normPlace (v : HeightOneSpectrum (𝓞 K)) : ℕ := Ideal.absNorm v.asIdeal

abbrev localModel (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) :
    WeierstrassCurve (v.adicCompletion K) :=
  (E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)

def GoodAt (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  (localModel E v).HasGoodReduction (v.adicCompletionIntegers K)

def frobTrace (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) : ℤ :=
  (normPlace v : ℤ) + 1 -
    (Nat.card ((localModel E v).reduction (v.adicCompletionIntegers K)).toAffine.Point : ℤ)

def frobAngle (E : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  Real.arccos ((frobTrace E v : ℝ) / (2 * Real.sqrt (normPlace v)))

def goodUpTo (E : WeierstrassCurve K) (x : ℝ) : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | GoodAt E v ∧ (normPlace v : ℝ) ≤ x}

def angleMean (E : WeierstrassCurve K) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑ᶠ v ∈ goodUpTo E x, f (frobAngle E v)) / (Nat.card (goodUpTo E x) : ℝ)

def Equidistributed (E : WeierstrassCurve K) (μ : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → Tendsto (angleMean E f) atTop (𝓝 (μ f))

def satoTate (f : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..π, f t * (2 / π * Real.sin t ^ 2)

def uniform (f : ℝ → ℝ) : ℝ := (1 / π) * ∫ t in (0 : ℝ)..π, f t

def halfUniformHalfDirac (f : ℝ → ℝ) : ℝ := (uniform f + f (π / 2)) / 2

abbrev fnField (E : WeierstrassCurve K) (L : Type) [Field L] [Algebra K L] : Type :=
  (E.baseChange L).toAffine.FunctionField

open Classical in
abbrev endGroup (E : WeierstrassCurve K) (L : Type) [Field L] [Algebra K L] : Type :=
  (E.toAffine.baseChange (fnField E L)).Point ⧸
    (Affine.Point.baseChange (W' := E.toAffine) L (fnField E L)).range

open Classical in
def HasCMOver (E : WeierstrassCurve K) (L : Type) [Field L] [Algebra K L] : Prop :=
  ¬ IsAddCyclic (endGroup E L)

open Classical in
def lawMeasure (E : WeierstrassCurve K) : (ℝ → ℝ) → ℝ :=
  if ¬ HasCMOver E (AlgebraicClosure K) then satoTate
  else if HasCMOver E K then uniform else halfUniformHalfDirac

def SatoTateNonCM : Prop :=
  ∀ (E : WeierstrassCurve K) [E.IsElliptic], ¬ HasCMOver E (AlgebraicClosure K) →
    Equidistributed E satoTate

def CMLawSplit : Prop :=
  ∀ (E : WeierstrassCurve K) [E.IsElliptic], HasCMOver E K → Equidistributed E uniform

def CMLawNonsplit : Prop :=
  ∀ (E : WeierstrassCurve K) [E.IsElliptic], HasCMOver E (AlgebraicClosure K) → ¬ HasCMOver E K →
    Equidistributed E halfUniformHalfDirac

def SatoTateLaw : Prop :=
  ∀ (E : WeierstrassCurve K) [E.IsElliptic], Equidistributed E (lawMeasure E)

def SatoTateLawAll : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], SatoTateLaw (K := K)

end ArtinAllFieldsProofs.ST
