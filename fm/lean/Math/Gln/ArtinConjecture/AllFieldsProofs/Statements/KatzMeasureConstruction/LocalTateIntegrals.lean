import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.Statement
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.X
open ArtinAllFieldsProofs.Z

variable {K : Type} [Field K] [NumberField K]

def unitSubgroupIndicator {w : FinitePlaceType K} (U : Subgroup (w.adicCompletion K)ˣ) : w.adicCompletion K → ℂ :=
  {x | ∃ u ∈ U, (u : w.adicCompletion K) = x}.indicator 1

def indUnits (w : FinitePlaceType K) : w.adicCompletion K → ℂ := {x : w.adicCompletion K | Valued.v x = 1}.indicator 1

def IsOpenUnits {w : FinitePlaceType K} (U : Subgroup (w.adicCompletion K)ˣ) : Prop :=
  IsOpen {x : w.adicCompletion K | ∃ u ∈ U, (u : w.adicCompletion K) = x} ∧ ∀ u ∈ U, Valued.v (u : w.adicCompletion K) = 1

def HeadTateOut : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : FinitePlaceType K) (c : (w.adicCompletion K)ˣ →* ℂˣ),
    (∀ u : (w.adicCompletion K)ˣ, Valued.v (u : w.adicCompletion K) = 1 → c u = 1) →
    ∀ ϖ : (w.adicCompletion K)ˣ,
      Valued.v (ϖ : w.adicCompletion K) = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) →
      ∀ᶠ s in far, zeta w ((w.adicCompletionIntegers K : Set (w.adicCompletion K)).indicator 1) (quasiCharacterFun c) s =
        mean w (indUnits w) * (1 - (c ϖ : ℂ) * (nrm K w : ℂ) ^ (-s))⁻¹

def HeadTateMid : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : FinitePlaceType K) (c : (w.adicCompletion K)ˣ →* ℂˣ) (U : Subgroup (w.adicCompletion K)ˣ),
    IsOpenUnits U → ∀ s : ℂ, zeta w (fun x => unitSubgroupIndicator U x * (quasiCharacterFun c x)⁻¹) (quasiCharacterFun c) s = mean w (unitSubgroupIndicator U)

def HeadTateP : Prop :=
  HeadTateFE →
  ∀ (K : Type) [Field K] [NumberField K] (w : FinitePlaceType K) (c : (w.adicCompletion K)ˣ →* ℂˣ), IsLocallyConstant c →
    ∀ U : Subgroup (w.adicCompletion K)ˣ, IsOpenUnits U → ∀ φ : w.adicCompletion K → ℂ, IsLocalSchwartz w φ →
      fourier w φ = (fun x => unitSubgroupIndicator U x * quasiCharacterFun c x) →
      ∀ᶠ s in far, zeta w φ (quasiCharacterFun c) s = mean w (unitSubgroupIndicator U) * (gamma w (quasiCharacterFun c) s)⁻¹

def HeadFourierInv : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (w : FinitePlaceType K) (φ : w.adicCompletion K → ℂ), IsLocalSchwartz w φ →
    fourier w (fourier w φ) = fun x => φ (-x)

end ArtinAllFieldsProofs.Z.X
