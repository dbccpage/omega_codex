import Gln.AnabelianGeometry.ReciprocityLaw.ProofDefs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Step
open NumberField Filter Topology Matrix Polynomial

def LayersExist : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    (∀ R : OpenSubgroup X.E, ∃ Y : X.Level, Y.R = R) ∧
    ∀ (Y : X.Level) (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (Y.Layer ℓ)

structure Density : Prop where
  natural : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (S : Set (Place K)) (T : Set (Place L)), NaturalDensityOne S →
    (∀ᶠ w in cofinite, w ∈ placesOver L S → w ∈ T) → NaturalDensityOne T
  dirichlet : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (S : Set (Place K)) (T : Set (Place L)), S.HasDirichletDensity 1 →
    (∀ᶠ w in cofinite, w ∈ placesOver L S → w ∈ T) → T.HasDirichletDensity 1
  dirichlet_of_natural : ∀ (K : Type) [Field K] [NumberField K] (S : Set (Place K)),
    NaturalDensityOne S → S.HasDirichletDensity 1
  univ : ∀ (K : Type) [Field K] [NumberField K], NaturalDensityOne (Set.univ : Set (Place K))

def Chebotarev : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (Place K)), S.HasDirichletDensity 1 →
    Dense {σ : GaloisGroup K | ∃ v ∈ S, IsFrobenius v σ}

def AbelianOfWeil : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ N : ℕ) [Fact ℓ.Prime]
    (ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]) (S : Set (Place K)),
    (∀ᶠ v in cofinite, UnramifiedAt ρ v) → NaturalDensityOne S →
    (∀ᶠ v in cofinite, v ∈ S → ∃ P, IsWeilPolynomial v.asIdeal.absNorm P ∧
      FrobeniusPolynomial ρ v P) → IsAbelian ρ

def AbelianCompanion : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p ℓ M N : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (ρ : GaloisGroup K →ₜ* GL (Fin M) ℚ_[p]) (ρ' : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ])
    (S : Set (Place K)), IsAbelian ρ → S.HasDirichletDensity 1 →
    (∀ᶠ v in cofinite, v ∈ S → ∃ P, FrobeniusPolynomial ρ v P ∧ FrobeniusPolynomial ρ' v P) →
    IsAbelian ρ'

def AbelianPure : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ N : ℕ) [Fact ℓ.Prime]
    (ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]), IsAbelian ρ → ∀ᶠ v in cofinite, PureAt ρ v

def AbelianFromCurves : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ N : ℕ) [Fact ℓ.Prime]
    (ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]), IsAbelian ρ → FromCurves ρ

def GoodReduction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    ∀ (Y : X.Level) (p : ℕ) [Fact p.Prime] (V : Y.Layer p), ∀ᶠ w in cofinite,
      w ∈ placesOver Y.L X.curvePlaces → UnramifiedAt V.ρ w → w ∈ Y.goodPlaces

def CurveOfLayers : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    (∀ (ℓ : ℕ) [Fact ℓ.Prime], X.Abelian ℓ) →
    (∀ Y : X.Level, Y.goodPlaces.HasDirichletDensity 1) → Nonempty (X.Model K)

def CurveOfAbelian : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime], X.IsHyperbolic →
    X.Abelian p → X.curvePlaces.HasDirichletDensity 1 → Nonempty (X.Model K)

def CurveOfWeights : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime], X.IsHyperbolic →
    X.Abelian p → {v | X.WeightsAt v}.HasDirichletDensity 1 → Nonempty (X.Model K)

def AbelianOfWeights : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime], X.IsHyperbolic →
    p ≠ 2 → (∀ v : Place K, (p : 𝓞 K) ∈ v.asIdeal → X.WeightsAt v) → X.FinitelyRamified p →
    (∀ (Y : X.Level) (V : Y.Layer p), ¬ HasFiniteConstituent V.ρ) → X.Abelian p

def AbelianOfBasis : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (ℓ : ℕ) [Fact ℓ.Prime], X.IsHyperbolic →
    (∀ R : OpenSubgroup X.E, ∃ (Y : X.Level) (V : Y.Layer ℓ), Y.R ≤ R ∧ IsAbelian V.ρ) → X.Abelian ℓ

def BaseChange : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic → X.Model K →
    ∀ v, v ∈ X.curvePlaces

def CompatibleOfCurve : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic → X.Model K → X.Compatible

def WeightsOfCurve : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic → X.Model K →
    ∀ v, X.WeightsAt v

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Step
