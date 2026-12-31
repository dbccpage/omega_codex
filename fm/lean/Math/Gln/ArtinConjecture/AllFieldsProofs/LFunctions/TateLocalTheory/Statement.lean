import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.X
open ArtinAllFieldsProofs.Z

variable {K : Type} [Field K] [NumberField K]

def quasiCharacterFun {w : FinitePlaceType K} (c : (w.adicCompletion K)ˣ →* ℂˣ) (x : w.adicCompletion K) : ℂ :=
  if h : x = 0 then 0 else (c (Units.mk0 x h) : ℂ)

def HeadMeanCheck : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : FinitePlaceType K),
    mean w ((w.adicCompletionIntegers K : Set (w.adicCompletion K)).indicator 1) = 1

def HeadPsiCheck : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : FinitePlaceType K), ∀ x ∈ w.adicCompletionIntegers K, localAdditiveCharacter w x = 1

def HeadTateFE : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : FinitePlaceType K) (c : (w.adicCompletion K)ˣ →* ℂˣ), IsLocallyConstant c →
    (∃ R : RatFunc ℂ, R ≠ 0 ∧ IsGamma w (quasiCharacterFun c) R) ∧ ∀ R R', IsGamma w (quasiCharacterFun c) R → IsGamma w (quasiCharacterFun c) R' → R = R'

def HeadGammaCheck : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : FinitePlaceType K), ArtinSoluble.X.Katz.selfDual (K := K) {w} = 1 →
    ∀ᶠ s in far, gamma w (quasiCharacterFun (1 : (w.adicCompletion K)ˣ →* ℂˣ)) s =
      (1 - (nrm K w : ℂ) ^ (-s)) / (1 - (nrm K w : ℂ) ^ (s - 1))

end ArtinAllFieldsProofs.Z.X
