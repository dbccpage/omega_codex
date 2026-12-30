import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.SeparatedWeights
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places

set_option linter.unusedSectionVars false
variable {P : Places}

structure Side (P : Places) (U : Type) where
  G0 : U → ℂ
  T0 : U → P.P → ℂ
  Tφ0 : U → P.P → ℂ
  Tψ0 : U → P.P → ℂ
  G : U → ℂ
  F : U → P.P → ℂ
  T : U → P.P → ℂ
  Tφ : U → P.P → ℂ
  Tψ : U → P.P → ℂ

namespace Side
variable {U : Type} [MeasurableSpace U]
def m0 (X : Side P U) (s : Shape P) (t : U) : ℂ := mon (X.T0 t) (X.Tφ0 t) (X.Tψ0 t) s
def m1 (X : Side P U) (s : Shape P) (t : U) : ℂ := mon (X.T t) (X.Tφ t) (X.Tψ t) s

structure HasFactorAnalyticInputs (X : Side P U) (m : Measure U) (bigp : P.P → Prop) (TT : Finset (P.P →₀ ℕ)) (L : ℝ) : Prop where
  mixedCondition : ∀ ν s, (∀ p ∈ ν.support, bigp p) →
    ∫ t, X.G0 t * mono (X.T0 t) ν * X.m0 s t ∂m = if ν ∈ TT then ∫ t, X.G t * mono (X.F t) ν * X.m1 s t ∂m else 0
  kzero : ∀ ν s, (∀ p ∈ ν.support, bigp p) → ν ∉ TT → ∫ t, X.G t * mono (X.F t) ν * X.m1 s t ∂m = 0
  fam : ∀ ν s, L < len (ν + s.1 + s.2.1 + s.2.2) → ∫ t, X.G0 t * mono (X.T0 t) ν * X.m0 s t ∂m = 0
  i0 : ∀ ν s, Integrable (fun t => X.G0 t * mono (X.T0 t) ν * X.m0 s t) m
  i1 : ∀ ν s, Integrable (fun t => X.G t * mono (X.F t) ν * X.m1 s t) m
  big : ∀ ν ∈ TT, ∀ p ∈ ν.support, bigp p
end Side

section two
variable {U U' ι : Type} [MeasurableSpace U] [MeasurableSpace U']

def separatedWeightInitialLines (X : Side P U) (X' : Side P U') (Fs : Finset ι) (d : ι → ℂ) (s₁ s₂ : ι → Shape P) (t : U × U') : ℂ :=
  separatedWeight Fs d s₁ s₂ (X.T0 t.1) (X.Tφ0 t.1) (X.Tψ0 t.1) (X'.T0 t.2) (X'.Tφ0 t.2) (X'.Tψ0 t.2)
def separatedWeightShiftedLines (X : Side P U) (X' : Side P U') (Fs : Finset ι) (d : ι → ℂ) (s₁ s₂ : ι → Shape P) (t : U × U') : ℂ :=
  separatedWeight Fs d s₁ s₂ (X.T t.1) (X.Tφ t.1) (X.Tψ t.1) (X'.T t.2) (X'.Tφ t.2) (X'.Tψ t.2)
def b0 (X : Side P U) (X' : Side P U') (l₁ l₂ : ℂ) (t : U × U') : P.P → ℂ := fun p => l₁ * X.T0 t.1 p + l₂ * st (X'.T0 t.2) p
def b1 (X : Side P U) (X' : Side P U') (l₁ l₂ : ℂ) (t : U × U') : P.P → ℂ := fun p => l₁ * X.T t.1 p + l₂ * st (X'.T t.2) p
def H0 (X : Side P U) (X' : Side P U') (Fs : Finset ι) (d : ι → ℂ) (s₁ s₂ : ι → Shape P) (t : U × U') : ℂ :=
  X.G0 t.1 * conj (X'.G0 t.2) * separatedWeightInitialLines X X' Fs d s₁ s₂ t
def ProductMonomialIntegrand (X : Side P U) (X' : Side P U') (Fs : Finset ι) (d : ι → ℂ) (s₁ s₂ : ι → Shape P) (ν₁ ν₂ : P.P →₀ ℕ)
    (t : U × U') : ℂ :=
  X.G t.1 * mono (X.F t.1) ν₁ * conj (X'.G t.2 * mono (X'.F t.2) ν₂) * separatedWeightShiftedLines X X' Fs d s₁ s₂ t
def SourceBilinearIntegral (m : Measure U) (m' : Measure U') (X : Side P U) (X' : Side P U') (Fs : Finset ι) (d : ι → ℂ)
    (s₁ s₂ : ι → Shape P) (l₁ l₂ : ℂ) (ν₁ ν₂ κ : P.P →₀ ℕ) : ℂ :=
  ∫ t, X.G0 t.1 * mono (X.T0 t.1) ν₁ * conj (X'.G0 t.2 * mono (X'.T0 t.2) ν₂) * separatedWeightInitialLines X X' Fs d s₁ s₂ t *
    mono (b0 X X' l₁ l₂ t) κ ∂(m.prod m')

variable (hMexp : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (m : Measure U) (m' : Measure U') [SigmaFinite m] [SigmaFinite m']
  (X : Side P U) (X' : Side P U') (bigp : P.P → Prop) (TT : Finset (P.P →₀ ℕ)) (L : ℝ)
  (hX : X.HasFactorAnalyticInputs m bigp TT L) (hX' : X'.HasFactorAnalyticInputs m' bigp TT L) (Fs : Finset ι) (d : ι → ℂ) (s₁ s₂ : ι → Shape P) (l₁ l₂ : ℂ)

include hMexp hX hX' in
theorem sourceBilinearIntegral_exp (ν₁ ν₂ κ : P.P →₀ ℕ) :
    Integrable (fun t => X.G0 t.1 * mono (X.T0 t.1) ν₁ * conj (X'.G0 t.2 * mono (X'.T0 t.2) ν₂) *
      separatedWeightInitialLines X X' Fs d s₁ s₂ t * mono (b0 X X' l₁ l₂ t) κ) (m.prod m') ∧
    SourceBilinearIntegral m m' X X' Fs d s₁ s₂ l₁ l₂ ν₁ ν₂ κ =
      ∑ q ∈ Fs ×ˢ Finset.HasAntidiagonal.antidiagonal κ, (d q.1 * bw l₁ l₂ κ q.2) *
        ((∫ t, X.G0 t * mono (X.T0 t) ν₁ * X.m0 (s₁ q.1 + (q.2.1, 0, 0)) t ∂m) *
          conj (∫ t, X'.G0 t * mono (X'.T0 t) ν₂ * X'.m0 (s₂ q.1 + (monomialCompBar q.2.2, 0, 0)) t ∂m')) :=
  exp_int hMexp m m' Fs d s₁ s₂ l₁ l₂ κ X.G0 (fun t => mono (X.T0 t) ν₁) X.T0 X.Tφ0 X.Tψ0 X'.G0
    (fun t => mono (X'.T0 t) ν₂) X'.T0 X'.Tφ0 X'.Tψ0 (fun s => hX.i0 ν₁ s) (fun s => hX'.i0 ν₂ s)

include hMexp hX hX' in
theorem target_eq_sum_integral_mul_conj_integral (ν₁ ν₂ κ : P.P →₀ ℕ) :
    Integrable (fun t => ProductMonomialIntegrand X X' Fs d s₁ s₂ ν₁ ν₂ t * mono (b1 X X' l₁ l₂ t) κ) (m.prod m') ∧
    monomialMoment (m.prod m') (ProductMonomialIntegrand X X' Fs d s₁ s₂ ν₁ ν₂) (b1 X X' l₁ l₂) κ =
      ∑ q ∈ Fs ×ˢ Finset.HasAntidiagonal.antidiagonal κ, (d q.1 * bw l₁ l₂ κ q.2) *
        ((∫ t, X.G t * mono (X.F t) ν₁ * X.m1 (s₁ q.1 + (q.2.1, 0, 0)) t ∂m) *
          conj (∫ t, X'.G t * mono (X'.F t) ν₂ * X'.m1 (s₂ q.1 + (monomialCompBar q.2.2, 0, 0)) t ∂m')) :=
  exp_int hMexp m m' Fs d s₁ s₂ l₁ l₂ κ X.G (fun t => mono (X.F t) ν₁) X.T X.Tφ X.Tψ X'.G
    (fun t => mono (X'.F t) ν₂) X'.T X'.Tφ X'.Tψ (fun s => hX.i1 ν₁ s) (fun s => hX'.i1 ν₂ s)

end two
end ArtinGaloisProofs.A6Flat
