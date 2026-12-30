import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.Statements.SatoTate.Statement

set_option autoImplicit false

noncomputable section

open scoped NumberField Real
open IsDedekindDomain NumberField Filter Topology Asymptotics

namespace ArtinAllFieldsProofs.ST

def symTrace (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), Real.cos (((n : ℝ) - 2 * (i : ℝ)) * t)

def SatoTateMoments : Prop :=
  ∀ n : ℕ, satoTate (symTrace n) = if n = 0 then 1 else 0

def SatoTateWeylCriterion : Prop :=
  ∀ {ι : Type} (S : ℝ → Finset ι) (θ : ι → ℝ), (∀ i, θ i ∈ Set.Icc 0 π) →
    (∀ᶠ x in atTop, (S x).Nonempty) →
    (∀ n : ℕ, 1 ≤ n →
      Tendsto (fun x => (∑ i ∈ S x, symTrace n (θ i)) / ((S x).card : ℝ)) atTop (𝓝 0)) →
    ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun x => (∑ i ∈ S x, f (θ i)) / ((S x).card : ℝ)) atTop (𝓝 (satoTate f))

def GoodUpToFinite : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K) (x : ℝ), (goodUpTo E x).Finite

def LandauGood : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in atTop, c * (x / Real.log x) ≤ (Nat.card (goodUpTo E x) : ℝ)

def SymSumLittleO : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    ¬ HasCMOver E (AlgebraicClosure K) → ∀ n : ℕ, 1 ≤ n →
      (fun x : ℝ => ∑ᶠ v ∈ goodUpTo E x, symTrace n (frobAngle E v)) =o[atTop]
        (fun x : ℝ => x / Real.log x)

def CMSplitNode : Prop :=
  ∀ {K : Type} [Field K] [NumberField K], CMLawSplit (K := K)

def CMNonsplitNode : Prop :=
  ∀ {K : Type} [Field K] [NumberField K], CMLawNonsplit (K := K)

def Join : Prop :=
  SatoTateWeylCriterion → GoodUpToFinite → LandauGood → SymSumLittleO → CMSplitNode → CMNonsplitNode →
    ∀ {K : Type} [Field K] [NumberField K], SatoTateLaw (K := K)

end ArtinAllFieldsProofs.ST
